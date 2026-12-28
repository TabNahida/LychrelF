"""Exact maximum of non-root parents of one decimal target.

Check an arbitrary target with --target. The two rows correspond to
intermediate words with the target's width and with one digit less.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_ancestry as ancestry, proof_replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_parents.json"
MODULES = ancestry.MODULES + (
    "DecimalRise", "DecimalRiseBound", "DecimalRiseFan", "DecimalRiseJoin", "DecimalImbalance",
    "DecimalNoEven", "DecimalJointUpper", "DecimalJointLower", "DecimalIntegerParents",
    "DecimalJointGrowth", "DecimalBothWidths", "DecimalLengthSplit", "DecimalTotal")
KEYS = ["DecimalAncestor.Rise."+s for s in (
    "totalUpper", "totalAttained", "mixedWords", "mixed", "adjacent",
    "upper", "attainable", "atMost", "attainedAll", "upperCover", "parityEnd", "uniqueTwo",
    "combinedOdd", "longOdd", "longEven", "centerCount", "fullNecessary", "alternatives")]
LEAN = ROOT/"results/decimal_parents_lean.json"


def maximum(n):
    check(n >= 1, "positive target width required")
    if n < 3:
        return 1
    r = n//2
    loss = int(n%2 == 1 and r >= 4 and r%3 == 1)
    return ancestry.maximum(n) + 2**((n-3)//2) - loss


def add(n):
    return n+int(str(n)[::-1])


def target(n):
    if n <= 3:
        return (4, 22, 484)[n-1]
    r = n//2
    y = "5"+"9"*(r-1)+(str(4+r%2) if n%2 else "")+"0"*r
    return add(int(y))


def run(words):
    p = subprocess.run([ancestry.orbit.db.ENGINE/"decimal_parents"],
                       input="\n".join(map(str, words))+"\n",
                       capture_output=True, text=True)
    check(p.returncode == 0, "counter failed: "+p.stderr[-180:])
    data = [s.split() for s in p.stdout.splitlines()]
    check(len(data) == len(words) and all(len(row) == 8 for row in data), "incomplete answers")
    return data


def exhaustive(digits):
    """Directly evaluate T twice. All x and y are smaller than the target."""
    stop = 10**digits
    width = 1
    sources = bytearray(stop)
    for x in range(1, stop):
        if x == 10**width:
            width += 1
        y = add(x)
        if y < stop:
            sources[y] |= 2 if y >= 10**width else 1
    expected = defaultdict(lambda: [0]*8)
    for y, flags in enumerate(sources):
        if not flags:
            continue
        z = add(y)
        if z >= stop:
            continue
        offset = 0 if len(str(z)) == len(str(y)) else 4
        row = expected[z]
        row[offset] += flags & 1
        row[offset+1] += flags >> 1
        row[offset+2] += flags == 3
        row[offset+3] += 1
    records = [None]+[dict(width=n, total=0, target=0) for n in range(1, digits+1)]
    zero = [0]*8
    for left in range(1, stop, 20000):
        words = range(left, min(stop, left+20000))
        data = run(words)
        for z, row in zip(words, data, strict=True):
            counts = list(map(int, row))
            check(expected.get(z, zero) == counts, "counter at target "+str(z))
            total = counts[3]+counts[7]
            r = records[len(str(z))]
            if total > r["total"]:
                r.update(total=total, target=z)
    for r in records[1:]:
        check(r["total"] == maximum(r["width"]), "direct maximum")
    return records[1:]


def witnesses(widths):
    values = [target(n) for n in widths]
    rows = run(values)
    result = []
    for n, t, row in zip(widths, values, rows, strict=True):
        a, b, both, total, *other = map(int, row)
        check(len(str(t)) == n and total == maximum(n), "attainment at "+str(n))
        check(a+b-both == total and not any(other) and not both, "unexpected overlap")
        if n >= 4:
            check(b == 2**((n-3)//2), "shorter parents")
        result.append(dict(width=n, target=str(t), same=a, shorter=b, combined=total))
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--target")
    p.add_argument("--long", action="store_true", help="check every target with at most six digits")
    p.add_argument("--formal", action="store_true")
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    if args.target is not None:
        check(args.target.isascii() and args.target.isdigit() and args.target[0] != "0",
              "positive decimal target required")
        row, = run([args.target])
        print("width same shorter both union")
        print(len(args.target), *row[:4])
        if len(args.target) > 1:
            print(len(args.target)-1, *row[4:])
        return
    witnesses(list(range(1, 101)))
    if args.long:
        data = dict(least_targets=exhaustive(6),
                    witnesses=witnesses([1, 2, 3, 4, 5, 9, 15, 20, 21, 50, 100, 196, 1000]))
        store(REPORT, data, args.write)
        print("Checked all 999,999 targets and the larger examples.")
    if args.formal:
        with TemporaryDirectory() as folder:
            proof = proof_replay.verify(Path(folder), MODULES, KEYS)
        inputs = [Path("formal")/(name+".lean") for name in MODULES]
        proof["inputs"] = {str(p): proof_replay.replay.digest(ROOT/p) for p in inputs}
        store(LEAN, proof, args.write)
        print("Verified", proof["declarations_checked"], "declarations.")


if __name__ == "__main__":
    main()
