"""Classify coprime binary output periods, with independent carry checks and actual integers."""

import argparse
from itertools import product
import json
from math import gcd
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay, strip_limits as limits, strip_periods as strips  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402


MODULES = (*limits.MODULES, "BitTones", "BitPhases", "BitDrift", "BitAnchor",
           "BitTriple", "BitOdd", "BitPulse", "BitCoprime", "BitDisplay")
KEYS = ["Ribbon.Binary."+name for name in (
    "onlyBinary", "anyLength", "display", "binaryRule", "examplePair", "necessity",
    "tripleHigh", "anchored", "splitTones", "clash", "extract", "oddReturn",
    "tripleReturn", "fullPhases", "loop", "reverse", "primitive"
)] + ["Ribbon.characterize"]
LEAN = ROOT/"results/binary_strips_lean.json"
REPORT = ROOT/"results/binary_strips.json"


def unbounded(u, v):
    check(min(u, v) >= 2 and gcd(u, v) == 1, "need coprime periods >= 2")
    return min(u, v) == 2 and max(u, v) % 6 == 3


def witness(u, v):
    check(unbounded(u, v), "no such coprime pair")
    r = max(u, v)
    low = (0, 1)
    high = tuple(map(int, "100"+"101010"*((r-3)//6)))
    if v == 2:
        # Reverse the 2r columns and interchange low and high. Both carries return to zero.
        low, high = high[::-1], low[::-1]
    return low, high, (0, 0)


def successors(x, y, p):
    """Directly try the three possible sums and both high incoming carries."""
    c, d = divmod(p, 2)
    for total, bit in product(range(3), range(2)):
        f, lo = divmod(total+c, 2)
        out, hi = divmod(total+bit, 2)
        if (lo, hi, out) == (x, y, d):
            yield 2*f+bit


def table():
    edges = {}
    for x, y, p in product(range(2), range(2), range(4)):
        values = list(successors(x, y, p))
        if values:
            q, = values
            check((p+q+x-y) % 3 == 0, "bad modular identity")
            edges[x, y, p] = q
    return edges


def recurrent(graph):
    """Vertices and labeled edges that lie on directed cycles."""
    def reachable(p):
        seen, stack = {p}, [p]
        while stack:
            for _, q in graph[stack.pop()]:
                if q not in seen:
                    seen.add(q)
                    stack.append(q)
        return seen

    def cycle(p):
        r = [p]
        while True:
            row = [(y, q) for y, q in graph[r[-1]] if r[-1] in closure[q]]
            if not row:
                return frozenset()
            (_, q), = row
            if q == p:
                return frozenset(r)
            check(q not in r, "not a simple cycle")
            r.append(q)

    closure = {p: reachable(p) for p in graph}
    components = sorted(len(c) for c in {cycle(p) for p in graph} if c)
    return components


def anchor(s, w):
    """X starts with 100w. Enumerate shifts t and high potentials b modulo 3."""
    arcs = {}
    for t, b in product(range(3), repeat=2):
        nxt = arcs[t, b] = []
        for y in (0, 1):
            a = (t, 1-t+s, t-1+s, 1-t)
            if all(x != y or (b-z) % 3 != 2-x for x, z in zip((1, 0, 0, w), a)):
                nxt.append((y, ((t+s) % 3, (y-b) % 3)))
    return arcs


def triple(edges):
    """Read an unknown low word against the three phases of 001."""
    out = {}
    for p in product(range(4), repeat=3):
        row = out[p] = []
        for x in (0, 1):
            q = tuple(edges.get((x, y, s)) for y, s in zip((0, 0, 1), p))
            if None not in q:
                row.append((x, q[-1:]+q[:-1]))
    return out


def jobs():
    for u in range(2, 14):
        for v in range(u+1, 40 if u == 2 else 28-u):
            if gcd(u, v) == 1:
                yield 2, u, v


def census():
    spec = "".join(f"{b} {u} {v}\n" for b, u, v in jobs())
    rows = subprocess.run([ROOT/"build/native/strip_limits"], input=spec, text=True,
                          stdout=subprocess.PIPE, check=True).stdout.splitlines()
    return parse(rows)


def parse(rows):
    data = []
    for job, line in zip(jobs(), rows, strict=True):
        b, u, v, m, count, full, x, y, p = line.split()
        check(tuple(map(int, (b, u, v))) == job, "unexpected job order")
        data.append([*job, int(m), int(count), int(full), x, y, int(p)])
    return data


def verify(row):
    b, u, v, m, count, full, low, high, p = row
    check((m == -1) == unbounded(u, v), "classification differs from census")
    check(0 < count <= full and 0 <= p < 4, "invalid census totals")
    x, y = tuple(map(int, low)), tuple(map(int, high))
    check(len(x) == u and len(y) == v, "wrong period length")
    if p >= 2:
        x, y, p = tuple(1-a for a in x), tuple(1-a for a in y), 3-p
    h = divmod(p, 2)
    if m < 0:
        strips.integer(b, x, y, h, 4*u*v)
    else:
        check(v <= m < 4*u*v, "outside the census range")
        strips.integer(b, x, y, h, m, cycle=False)
        check(strips.trace(b, x, y, h, m+1) is None, "nonmaximal sample")


def report(rows):
    check([tuple(r[:3]) for r in rows] == list(jobs()), "wrong job list")
    for r in rows:
        verify(r)
    edges = table()
    sizes = [recurrent(anchor(s, w)) for s, w in product((1, 2), (0, 1))]
    check(sizes == [[3], [3], [3], [3, 3]], "anchor cycles")
    six = recurrent(triple(edges))
    check(six == [2, 6, 6], "triple cycles")
    examples = []
    for n in (*range(3, 202, 6), 999, 3003):
        for u, v in ((2, n), (n, 2)):
            strips.integer(2, *witness(u, v), 2*n+3)
            if n in (3, 9):
                examples.append(strips.example(2, *witness(u, v), 2*n+3))
    return dict(anchor_cycles=sizes, triple_cycles=six, native_reach_v=sum(r[5] for r in rows),
                jobs=len(rows), native_unbounded=sum(r[3] == -1 for r in rows),
                examples=examples, rows=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true", help="rerun the C++ census")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    rows = census() if args.search else json.loads(REPORT.read_text())["rows"]
    result = report(rows)
    store(REPORT, result, args.write)
    print("Verified", result["jobs"], "binary cases", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)
        print("Replayed", proof["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
