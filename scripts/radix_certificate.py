"""Verify the exact one-digit shift criterion in every power-of-two radix."""
from __future__ import annotations

import argparse
from collections import Counter
from math import comb
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import power_cuts, proof_replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT / "results/radix_certificate.json"
LEAN = ROOT / "results/radix_certificate_lean.json"
MODULES = (*power_cuts.MODULES, "MiddleDigits", "PowerRoots", "ShiftEdge", "ShiftGraph",
           "ShiftClock", "ShiftParse", "ShiftCert", "ShiftHalf", "ShiftCount", "ShiftCensus",
           "ShiftDetect", "ShiftPrefix", "ShiftRigidity", "ShiftMersenne")
KEYS = ["Shift."+k for k in ("characterization", "certificate", "one", "many", "exact",
                                  "recursion", "census", "short", "sharp", "atTwoHundred",
                                  "atOneThousand", "multiple", "detect", "rigidity",
                                  "three", "exception", "possibilities", "counterexample")]

EXPONENTS = (1, 2, 3, 4)
BITS = 32


def amount(d, k=1):
    """Number of d-digit inputs with at least k consecutive exact shifts."""
    if k < 1:
        raise ValueError("a positive number of shifts is required")
    n = (d-k-7)//2
    return sum(comb(n+1-(k+1)*j, 2*j+1) for j in range(n//(k+3)+1))


def counts(k, top):
    """Coupled recursion using the solutions with zero outer gap."""
    data = []
    gap = 1
    for i in range(top+1):
        if i >= k+3:
            gap += data[i-k-3]
        data.append(gap+(data[-1] if i else 0))
    return data


def strips(n, k, e):
    """All strips of width 7+k+2n+e with internal heights at least k."""
    for g in range(n+1):
        yield g, k+2*(n-g)+e, g
        for h in range(k, n-g-2):
            for inner in strips(n-g-h-3, k, e):
                yield (g, h, *inner, h, g)


def shapes(d, k=1):
    if k < 1:
        raise ValueError("a positive number of shifts is required")
    n, e = divmod(d-7-k, 2)
    for l in strips(n, k, e):
        yield tuple(3+g+h for g, h in zip(l[::2], (*l[1::2], 1), strict=True))


def integer(b, digits):
    x = 0
    for d in digits:
        x = x*b+d
    return x


def witness(r, a):
    b = 2**r
    k = min(power_cuts.heights(a))
    seed = power_cuts.encode(b, a)
    word = seed
    for i in range(k+1):
        for _ in range(r+1):
            check(word != word[::-1], "early palindrome")
            word = power_cuts.step(b, word)
        check((word == seed+(0,)*(i+1)) == (i < k), "first missed shift")
    return integer(b, seed), k


def predicted(r):
    expected = {}
    for d in range(1, BITS//r+1):
        for a in shapes(d):
            check(sum(a) == d, "length")
            x, k = witness(r, a)
            check((d, x) not in expected, "duplicated word")
            expected[d, x] = k
        for k in range(1, d+1):
            check(sum(w == d and j >= k for (w, _), j in expected.items()) == amount(d, k),
                  "consecutive equalities")
    return expected


def compare(r, expected, raw):
    seen = {}
    tested = {}
    for row in raw.splitlines():
        kind, *fields = row.split()
        exponent, d, x, *tail = map(int, fields)
        check(exponent == r, "wrong base")
        if kind == "X":
            check((d, x) not in seen and len(tail) == 1, "invalid witness record")
            seen[d, x] = tail[0]
        elif kind == "D":
            check(d not in tested and not tail, "invalid domain record")
            tested[d] = x
        else:
            raise ValueError("unknown record")
    check(tested == {d: (1 << (d*r))-(1 << ((d-1)*r)) for d in range(1, BITS//r+1)},
          "search domain")
    check(seen == expected, "native enumeration")


def mersenne(q):
    """In base 2**q-1 the five-digit witness has unequal delays 1 and q."""
    if q < 2:
        raise ValueError("base must exceed one")
    b = (1 << q)-1
    seed = (1, 0, b-1, b-2, b-1)
    y = power_cuts.step(b, seed)
    for i in range(q):
        t = 2**i
        check(y == (t, 0, b-t, b-t-1, b-1, t-1), "Mersenne phases")
        y = power_cuts.step(b, y)
    check(y == seed+(0, 0), "unequal second shift")
    return seed


def revisit(b, seed, limit=32):
    y = seed
    for t in range(1, limit+1):
        y = power_cuts.step(b, y)
        if y == y[::-1]:
            return t
    return None


def verify(path=None):
    for k in (1, 2, 3, 4, 15, 70, 289):
        for n, value in enumerate(counts(k, 496)):
            d = 7+k+2*n
            check(amount(d, k) == amount(d+1, k) == value, "recurrence")
    data = []
    for r in EXPONENTS:
        expected = predicted(r)
        top = BITS//r
        if path:
            raw = subprocess.check_output([path, str(r), str(top)], text=True)
            compare(r, expected, raw)
        data.append(dict(base=1 << r, width_limit=top, inputs=(1 << (r*top))-1,
                         matches=len(expected),
                         by_exact_duration=[list(u) for u in sorted(Counter(expected.values()).items())]))
    for r in (8, 16, 31, 127):
        for a in ((4, 4), (12, 4), (7, 5, 6, 5), (5, 7, 8, 10, 6, 4)):
            witness(r, a)
    for q in range(2, 130):
        mersenne(q)
    rows = [[b, integer(b, mersenne(q)), revisit(b, mersenne(q))]
            for q, b in ((2, 3), (3, 7))]
    check(rows == [[3, 104, 16], [7, 2736, 12]], "palindrome exception")
    return dict(native=data, unequal_returns=rows, selected=[
        dict(width=d, one=amount(d), two=amount(d, 2), ten=amount(d, 10))
        for d in (8, 16, 32, 64, 100, 200, 1000)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--native", type=Path, help="built radix_certificate executable")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.write and not args.native:
        parser.error("--write requires independent direct scans via --native")
    report = verify(args.native)
    store(REPORT, report, args.write)
    print(sum(row["matches"] for row in report["native"]), "matches across four bases")
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN, proof_replay.verify(Path(tmp), MODULES, KEYS), args.write)
        print("Verified the shift criterion, strict orbits, sharp duration and exact counts")


if __name__ == "__main__":
    main()
