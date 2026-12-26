"""Check protected ends and comparison tables by ordinary arithmetic."""
from __future__ import annotations

import argparse
from itertools import product
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import intersection, middle, proof_replay, verify_catalogue_export as replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

MODULES = (*replay.MODULES[:4], "MiddleDigits", "MiddleFlat", "MiddleGrowth", "MiddleDefect",
           "MiddleBound", "MaximumWord", "MaximumFactor", "MaximumTime", "MaximumSplit",
           "MaximumCross", "GuardColumns", "GuardStep", "GuardReference", "GuardTime",
           "GuardFirst", "GuardWords", "GuardCompare", "GuardDecimal",
           "GuardCopy", "GuardPad", "GuardSplice", *intersection.MODULES[4:13],
           "SetBase2", "SetBase3", "GuardAll", "GuardOrder", "GuardKernel", "GuardMatrix")
KEYS = ["Guard."+key for key in (
    "protected_time", "any_base", "fast", "decimal", "ordinary_pal", "Head.result",
    "compare", "comparison", "comparison_fast", "comparison_decimal", "comparison_at",
    "decimal_coefficient", "nines", "long_comparison", "thousand",
    "Copies.inherits", "Padded.history", "Splice.valid", "Splice.of_diagonal",
    "Splice.all_bases", "Order.size", "Order.members", "Order.no_repeat",
    "Order.hit_kernel", "Order.miss_kernel", "Order.matrix")]


def encode(b, k, u, x, y, prefix=None):
    """Both inputs are most significant first in their own half, before reversal."""
    check(b > 1 and k > 0 and u >= 0 and len(x) == len(y), "dimensions")
    check(all(0 <= d < b for digits in (x, y) for d in digits), "base")
    n = prefix if prefix is not None else b**k-1
    check(b**(k-1) <= n < b**k, "prefix width")
    n *= b
    for d in x:
        n = n*b+d
    n *= b**u
    for d in reversed(y):
        n = n*b+b-1-d
    return n*b**(k+1)


def safe_steps(b, k):
    """Return the last step certified by the width budget, and its gain."""
    check(b >= 4 and k >= 1, "reference")
    r = (b-1).bit_length()
    n, t, g = b**(k+1)-1, 0, 0
    while True:
        rev, width = middle.reverse_width(b, n)
        h = width-k-1
        if t+(r-1)*h > r*k:
            return t-1, g
        g = h
        n += rev
        t += 1


def visits(b, n, t):
    result = []
    for j in range(t+1):
        rev = middle.reverse_width(b, n)[0] if b != 10 else int(str(n)[::-1])
        if n == rev:
            result.append(j)
        n += rev
    return result


def rank2(rows):
    basis = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in basis:
                basis[i] = row
                break
            row ^= basis[i]
    return len(basis)


def copy_prefix(b, k):
    """Use the time-one palindrome of the empty set-intersection input."""
    start = intersection.value(b, intersection.encode(b, "", ""))
    a = start + middle.reverse_width(b, start)[0]
    rev, w = middle.reverse_width(b, a)
    check(rev == a and w == {2: 33, 3: 82}[b] and w <= k, "palindromic prefix")
    return a*b**(k-w), k-w


def table(b, k, u, m):
    if b < 4:
        prefix, t = copy_prefix(b, k)
        g = None
    else:
        prefix = None
        t, g = safe_steps(b, k)
    inputs = list(product(range(b), repeat=m))
    rows = []
    for x in inputs:
        row = 0
        for j, y in enumerate(inputs):
            n = encode(b, k, u, x, y, prefix)
            hit = visits(b, n, t+1)
            predicted = all(i <= j for i, j in zip(x, y))
            check(hit == ([1] if predicted else []), "comparison")
            row |= bool(hit) << j
        rows.append(row)
    mask = (1 << len(inputs))-1
    ranks = [rank2(rows), rank2(row ^ mask for row in rows)]
    check(ranks == [b**m, b**m-1], "rank")
    return dict(base=b, guard=k, padding=u, payload=m, width=2*(k+m+1)+u,
                additions=t+1, gain=g, checked=b**(2*m), ranks_mod_2=ranks)


def report():
    tables = [table(*params) for params in (
        (2, 34, 0, 4), (2, 93, 1, 3), (3, 84, 0, 3), (3, 93, 3, 2),
        (4, 1, 0, 2), (4, 8, 3, 3), (5, 7, 1, 2), (7, 6, 5, 2),
        (8, 4, 0, 2), (9, 9, 3, 1), (10, 5, 0, 2), (10, 8, 1, 2),
        (11, 12, 7, 1), (13, 15, 0, 1), (16, 12, 1, 1), (17, 11, 0, 1))]
    check(safe_steps(10, 100) == (175, 75), "decimal reference")
    prefix = 10**101-1
    n = prefix
    for _ in range(175):
        n += int(str(n)[::-1])
    q, rem = divmod(n, prefix)
    check(rem == 0 and q-1 ==
          861025486126905516173939716155466891900701336438491960627385491269415369842,
          "decimal coefficient")
    large = []
    for x, y in (([0]*399, [9]*399), ([9]*399, [0]*399),
                 ([7]*399, [7]*399), ([0]*398+[9], [1]*398+[8])):
        n = encode(10, 100, 0, x, y)
        hit = visits(10, n, 176)
        check(len(str(n)) == 1000 and hit == ([1] if all(a <= c for a, c in zip(x, y)) else []),
              "1000-digit construction")
        large.append(hit)
    return dict(sources={name: replay.digest(ROOT/"formal"/(name+".lean")) for name in MODULES},
                tables=tables, decimal=dict(k=100, gain=75, step=175, coefficient=str(q-1),
                                            width_1000_visits_through_176=large))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--keep", type=Path, help="retain Lean exports in this directory")
    args = parser.parse_args()
    if args.keep and not args.lean:
        parser.error("--keep requires --lean")
    data = report()
    store(ROOT/"results/guard.json", data, args.write)
    print("Checked", sum(x["checked"] for x in data["tables"]), "pairs and four long cases", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(args.keep or Path(tmp), MODULES, KEYS)
        store(ROOT/"results/guard_lean.json", proof, args.write)
        print("Checked", proof["declarations_checked"], "declarations with both kernels")


if __name__ == "__main__":
    main()
