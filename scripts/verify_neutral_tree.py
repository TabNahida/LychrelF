#!/usr/bin/env python3
"""Check the power-of-two counting law against literal column equations."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.neutral_tree import counts, moves, unrank  # noqa: E402
from lychrelf.powers import power_of_two_family  # noqa: E402
from scripts.native import executable  # noqa: E402

REPORT = ROOT / "results/neutral_tree.json"


def check(test, message):
    if not test:
        raise ArithmeticError(message)


def direct(b, m, e, c):
    """Solve backwards from q_m=b-1 without mask transition rules."""
    high = c ^ ((1 << m)-1) ^ e

    def invert(i, r, C, H):
        if i < 0:
            yield (C ^ H ^ ((1 << m)-1), C), r, min(r+1, 2*b-1-r)
            return
        low, h = (c >> i) & 1, (high >> i) & 1
        for out in (0, 1):
            for carry in (0, 1):
                q, rem = divmod(r+b*(out+h)-low-carry, 2)
                if rem or not 0 <= q <= 2*b-2:
                    continue
                if 0 <= q+low-b*out < b and 0 <= q+carry-b*h < b:
                    yield from invert(i-1, q, C*2+out, H*2+carry)
    return invert(m-1, b-1, 0, 0)


def columns(b, m):
    n = 1 << m
    edge_count = 0
    for e in range(n):
        for c in range(n):
            forward = list(moves(b, m, (e, c)))
            check(sorted(forward) == sorted(direct(b, m, e, c)), "direct column mismatch")
            for v, q, w in forward:
                check(((e, c), q, w) in moves(b, m, v, backwards=True), "inverse edge")
            edge_count += len(forward)
    check(edge_count == n*(2*n-1), "edge total")
    return dict(base=b, steps=m, states=n*n, edges=edge_count)


def spectral(m):
    """Enclose the full weighted growth factor by exact integer ratios."""
    b = 1 << m
    rows = [[(e*b+c, w) for (e, c), _, w in moves(b, m, divmod(i, b))]
            for i in range(b*b)]
    w = [1]*len(rows)
    scale = 100000
    for j in range(1, 401):
        y = [sum(w[k]*a for k, a in row) for row in rows]
        if j % 20 == 0:
            check(min(w)>0, "zero coordinate")
            lo = min(v*scale//u for v, u in zip(y, w))
            hi = max((v*scale+u-1)//u for v, u in zip(y, w))
            if hi-lo == 1:
                check(all(lo*u <= scale*v <= hi*u for v, u in zip(y, w)),
                      "spectral certificate")
                return dict(base=b, scale=scale, lower=lo, upper=hi, iterations=j)
        shift = max(0, max(y).bit_length()-128)
        w = [v >> shift for v in y]
    raise ArithmeticError("no spectral bracket")


def add(b, w):
    carry = 0
    digits = []
    for x, y in zip(w, reversed(w)):
        carry, d = divmod(x+y+carry, b)
        digits.append(d)
    if carry:
        digits.append(carry)
    return tuple(reversed(digits))


def seeds(b, last, exe):
    m = b.bit_length()-1
    tested = 0
    small = counts(b, last)
    inputs = "".join(f"{b} {k} {even} {j}\n" for k, n in enumerate(small)
                     for even in range(2) for j in range(n))
    lines = iter(subprocess.check_output([exe], input=inputs, text=True).splitlines())
    for k, n in enumerate(small):
        for even in (False, True):
            target = power_of_two_family(b, k+2+int(even))[0 if even else m+1][::-1]
            seen = set()
            for j in range(n):
                w = unrank(b, k, j, even=even)
                check(tuple(map(int, next(lines).split())) == (n, *w), "C++ seed disagrees")
                check(w not in seen and len(w)==9+2*k+int(even), "repeated or wrong length")
                seen.add(w)
                for _ in range(m+1):
                    check(w[0] and w != w[::-1], "initial segment")
                    w = add(b, w)
                check(w == target, "wrong join")
                tested += 1
    check(next(lines, None) is None, "extra native words")
    return dict(base=b, last_pairs=last, counts=small, tested=tested)


def run(bin_dir=None):
    rows = [columns(d*(1 << m), m) for m in range(1, 8) for d in (1, 3)]
    rates = [spectral(m) for m in range(1, 9)]
    with executable("power_preimage", bin_dir=bin_dir, gmp=True) as exe:
        tests = [seeds(b, k, exe) for b, k in ((2, 8), (4, 5), (8, 3), (16, 2), (32, 2))]
    names = ("lychrelf/neutral_tree.py", "lychrelf/powers.py",
             "scripts/verify_neutral_tree.py", "scripts/power_preimage.py",
             "scripts/power_preimage.cpp", "scripts/neutral_tree.hpp")
    hashes = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in names}
    return dict(columns=rows, spectral=rates, unrank=tests, hashes=hashes)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--bin-dir", type=Path)
    args = parser.parse_args()
    result = run(args.bin_dir)
    data = json.dumps(result, indent=2)+"\n"
    if args.write:
        REPORT.write_text(data)
    check(data == REPORT.read_text(), "neutral tree report mismatch")
    print("Verified", sum(r["edges"] for r in result["columns"]), "column transitions,",
          len(result["spectral"]), "spectral brackets and",
          sum(r["tested"] for r in result["unrank"]), "indexed seeds")
