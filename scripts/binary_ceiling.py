"""Test the sharp binary two-period bound on carrier tables, the native census and integers."""

import argparse
from itertools import product
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import binary_strips as bits, proof_replay, strip_periods as strips  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402


MODULES = (*bits.MODULES, "BitDelta", "BitPairs", "BitInterior", "BitBothOdd", "BitMarks",
           "BitCeiling", "BitStair")
KEYS = ["Ribbon.Binary."+name for name in (
    "exactBeyond", "onBoundary", "sharpWindow", "equalWindow", "binaryTwo", "halfClosure",
    "alternatingLow", "bothOdd", "close", "oddWalk", "markStep", "tagRule", "interior",
    "noRun", "compareThree", "Stair.reach", "Stair.hop", "Stair.prim", "readSegment",
    "binaryRule", "display"
)]
LEAN = ROOT/"results/binary_ceiling_lean.json"
REPORT = ROOT/"results/binary_ceiling.json"


def normalize(x, y, p, reverse=False):
    """Turn a walk of length 4v into an integer-ready walk. The length is a
    multiple of both periods, so the reversed phases start at their last bits.
    """
    if reverse:
        result = strips.trace(2, x, y, divmod(p, 2), 4*len(y))
        check(result, "cannot reverse a failed walk")
        a, d = result[1]
        x, y, p = y[::-1], x[::-1], 2*d+a
    if p >= 2:
        x, y, p = tuple(1-i for i in x), tuple(1-i for i in y), 3-p
    return x, y, divmod(p, 2)


def boundary(u, v):
    """Reach exactly two joint periods. In the unbounded case use a closed path."""
    if bits.unbounded(u, v):
        return bits.witness(u, v)
    check(min(u, v) == 2, "2uv pairs require an alternating side")
    n = max(u, v)
    a = int(n % 6 == 1)
    return normalize((0, 1), tuple((a+i) % 2 for i in range(n)), 3-a, v == 2)


def local():
    edges = bits.table()

    def tag(x, p):
        return int(p == 3*(1-x))

    count = [0, 0, 0, 0]
    for x, y, p, q in product(range(2), range(2), range(4), range(4)):
        a, b = edges.get((x, y, p)), edges.get((x, y, q))
        if a is None or b is None or p == q:
            continue
        if (p-q) % 3 == 0:
            check(x == y and (a, b) == (p, q), "equal residues")
            count[0] += 1
            continue
        check(tag(x, p)+tag(x, q)+tag(1-x, a)+tag(1-x, b) == (x == y), "mark")
        count[1] += 1
        for r in range(4):
            if (p+r-2*q) % 3 == 0 and (x, y, r) in edges:
                check(tag(x, p) == tag(x, r), "mark at seam")
                count[2] += 1
        for z, f, w in product(range(2), repeat=3):
            c, d = edges.get((x, z, a)), edges.get((x, z, b))
            if c is None or d is None:
                continue
            check(x != y or x != z, "identical double bits")
            if (f, w, c) not in edges or (f, w, d) not in edges:
                continue
            count[3] += 1
            if f == x:
                check(y == x and z != x, "constant triple")
            if y == x and z != x and w != x:
                check(f == x, "forced third bit")
    return dict(zip(("same", "marks", "seams", "triples"), count, strict=True))


def report():
    stats = local()
    rows = json.loads(bits.REPORT.read_text())["rows"]
    check([tuple(r[:3]) for r in rows] == list(bits.jobs()), "job list")
    reached = 0
    for row in rows:
        bits.verify(row)
        _, u, v, m = row[:4]
        check((m < 0 or m >= 2*u*v) == (u == 2), "wrong equality case")
        check(m <= 2*u*v, "too many pairs")
        reached += int(m == 2*u*v)
    examples = []
    tests = 0
    for n in (*range(3, 202, 2), 997, 1001, 3003):
        for u, v in ((2, n), (n, 2)):
            m, args, cycle = 4*n, boundary(u, v), bits.unbounded(u, v)
            strips.integer(2, *args, m, cycle=cycle)
            if not cycle:
                check(strips.trace(2, *args, m+1) is None, "extra column")
            if u == 2 and n in (5, 7):
                examples.append(strips.example(2, *args, m, cycle=cycle))
            tests += 1
    return dict(local=stats, jobs=len(rows), finite_at_bound=reached, integers=tests,
                examples=examples)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    result = report()
    store(REPORT, result, args.write)
    print("Verified", result["integers"], "integers and", result["jobs"], "census records")
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)
        print("Replayed", proof["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
