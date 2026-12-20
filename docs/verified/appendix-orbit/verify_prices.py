#!/usr/bin/env python3
"""Verify the decimal charges with independent arithmetic and sharpness rings."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
CPP = ROOT/"decimal_price.cpp"
CYCLE = ((8, 12, 9), (17, 5, 0), (8, 13, 5), (17, 6, 11),
         (8, 14, 8), (17, 8, 17), (8, 16, 16), (17, 13, 14))
FAST = set(zip(CYCLE, CYCLE[1:]+CYCLE[:1]))
N = 18*19*19


def check(cond, why):
    if not cond:
        raise ValueError(why)


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def encode(w):
    a, b, c = w
    check(1 <= a <= 18 and 0 <= b <= 18 and 0 <= c <= 18, "triple")
    return (a-1)*361+b*19+c


def inspect(i):
    # Evaluate each entire three-column sum as an integer. This avoids
    # implementing any of the individual carry recurrences in the producer.
    u, inner = divmod(i, 2)
    a, b, c = v = (u//361+1, u//19 % 19, u % 19)
    right = f"{(a+10*b+100*c)%1000:03d}"[::-1]
    left = f"{100*a+10*b+c+inner:03d}"
    out = tuple(int(x)+int(y) for x, y in zip(right, left[:3], strict=True))
    return encode(out), (1 if len(left) == 3 else -1), int((v, out) not in FAST), int(right == left[:3])


def verify(prices, edges, k, bound, ring):
    check(len(prices) == N and min(prices) == 0 and max(prices) == bound, "price range")
    check(len(edges) == N*2, "edge count")
    rest = [prices[i//2]+k*s-cost-prices[v] for i, (v, s, cost) in enumerate(edges)]
    check(min(rest) >= 0, "negative slack")
    check(all(0 <= i < 2*N and edges[i][0] == j//2
              for i, j in zip(ring, ring[1:]+ring[:1], strict=True)), "not closed")
    count = sum(edges[i][2] for i in ring)
    adv = sum(edges[i][1] == -1 for i in ring)
    check(0 < count == (len(ring)-2*adv)*k, "not optimal")
    return dict(coefficient=k, maximum=bound, zero_slack=rest.count(0), charged=sum(e[2] for e in edges),
                witness=dict(length=len(ring), growth=adv, paid=count, codes=ring),
                starting_196=prices[encode((7, 18, 7))])


def small_charges(fee, price):
    def ix(n):
        s = str(n)
        return sum((int(s[i])+int(s[-i-1]))*19**(2-i) for i in range(3))-361
    rows = [0]*100
    for n in range(99, 0, -1):
        nxt = n+int(str(n)[::-1])
        u, v = divmod(rows[nxt], 8) if nxt < 100 else (price[ix(nxt)], fee[ix(nxt)])
        step = 2*(len(str(nxt))-len(str(n)))-1
        u = max(0, u+35*step+1)
        v = max(0, v+2*step+int(str(nxt)==str(nxt)[::-1]))
        if v > 7 or u > 110:
            raise ValueError("short input")
        rows[n] = u*8+v
    return sum(m << (10*j) for j, m in enumerate(rows))



def run(tmp):
    compiled = {}
    for compiler, flags in (("g++", ["-O3"]), ("clang++", ["-O2", "-fsanitize=undefined",
                                                             "-fno-sanitize-recover=all"])):
        exe = tmp/"prices"
        subprocess.run([compiler, "-std=c++20", "-Wall", "-Wextra", *flags, CPP, "-o", exe],
                       check=True, timeout=180)
        here = {(m, tab): subprocess.check_output([exe]+(["--edges"] if tab else [])+
                                                (["--hits"] if m else []), timeout=180)
                for m in (0, 1) for tab in (0, 1)}
        check(not compiled or compiled == here, "cross-compiler output")
        compiled = here
        print("Generated tables with", compiler, flush=True)
    inverse = [inspect(i) for i in range(2*N)]
    result = {}
    tables = {}
    files = [Path(__file__), CPP, ROOT/"DecimalRings.lean"]
    for mode, name, data, module, generate in (
            (0, "deviations", "price.txt", "DecimalPrice.lean", serialize),
            (1, "matching", "pal.txt", "DecimalFees.lean", serialize_hits)):
        table = [tuple(map(int, row.split())) for row in compiled[mode, 1].splitlines()]
        check(table == [(e[0], e[1], e[2+mode]) for e in inverse], "transition")
        check(compiled[mode, 0] == (ROOT/data).read_bytes(), "certificate")
        meta, witness, *rows = [list(map(int, row.split())) for row in compiled[mode, 0].splitlines()]
        k, den, bound = meta
        size, *ring = witness
        check(size == len(ring) and den == 1, "header")
        check(",".join(map(str, ring)) in (ROOT/"DecimalRings.lean").read_text(), "Lean witness")
        prices = sum(rows, [])
        tables[name] = prices
        check(generate(prices).encode() == (ROOT/module).read_bytes(), "Lean price table")
        files += [ROOT/data, ROOT/module]
        cert = verify(prices, table, k, bound, ring)
        for reason, new_prices, new_ring in [
                ("negative slack", [0 if j == ring[0]//2 else p for j, p in enumerate(prices)], ring),
                ("not closed", prices, ring[1:])]:
            try:
                verify(new_prices, table, k, bound, new_ring)
            except ValueError as err:
                check(str(err) == reason, "wrong rejection "+str(err))
            else:
                raise ValueError("accepted damaged certificate")
        cert["damaged_rejected"] = ["negative slack", "not closed"]
        cert["transition_sha256"] = sha256(compiled[mode, 1]).hexdigest()
        result[name] = cert
        print("Verified", name, "coefficient", k, "on", 2*N, "edges including the tight ring")
    small = small_charges(tables["matching"], tables["deviations"])
    files.append(ROOT/"DecimalAll.lean")
    check(str(small) in files[-1].read_text(), "short-input table")
    print("Matched all 99 short-input charges with the Lean implementation.")
    return dict(short_inputs=99, states=N, edges=len(inverse), files={p.name: digest(p) for p in files}, **result)


def serialize(nums):
    rows = []
    for i in range(18):
        a = sum(q << (7*j) for j, q in enumerate(nums[361*i:361*(i+1)]))
        rows.append(f"  | {i+1} => {a}")
    return """import DecimalTriple

/-! One 7-bit price per triple of opposite digit sums, packed in
    lexicographic order. This file is generated from the C++ search. -/
namespace FourPhase.Triple
def packed : Nat → Nat
"""+ "\n".join(rows)+"""
  | _ => 0

def price (v : Triple) := (packed v.a >>> (7*(v.b*19+v.c)))%128
end FourPhase.Triple
"""


def serialize_hits(nums):
    rows = []
    for i in range(18):
        a = sum(q << (3*j) for j, q in enumerate(nums[361*i:361*(i+1)]))
        rows.append(f"  | {i+1} => {a}")
    return """import DecimalTriple

/-! One 3-bit price per triple of opposite digit sums, packedHits in
    lexicographic order. This file is generated from the C++ search. -/
namespace FourPhase.Triple
def packedHits : Nat → Nat
"""+ "\n".join(rows)+"""
  | _ => 0

def fee (v : Triple) := (packedHits v.a >>> (3*(v.b*19+v.c)))%8
end FourPhase.Triple
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        data = run(Path(tmp))
    path = ROOT/"prices.json"
    if args.write:
        path.write_text(json.dumps(data, indent=2, sort_keys=True)+"\n")
    check(data == json.loads(path.read_bytes()), "report")
    print("Verified both potential inequalities.")
