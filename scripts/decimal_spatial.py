"""Verify period transfer, the decimal time bound and actual counterexamples."""

from __future__ import annotations

import argparse
from fractions import Fraction
import subprocess
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.return_seeds import check, store  # noqa: E402

LEAN = ROOT / "results/decimal_spatial_lean.json"
REPORT = ROOT / "results/decimal_spatial.json"
MODULES = (
    "CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "MiddleDigits", "MiddleFlat",
    "MiddleGrowth", "MiddleDefect", "MiddleBound", "MaximumWord", "MaximumFactor", "MaximumTime",
    "MaximumSplit", "MaximumCross", "GuardColumns", "GuardStep", "GuardReference", "SpatialBase",
    "SpatialCarry", "SpatialBreak", "SpatialMove", "SpatialWall", "SpatialRun", "SpatialCompare",
    "GuardTime", "GuardFirst", "GuardCopy", "CopyColumns", "GaugeColumns", "SpatialClock",
    "SpatialGap", "MarkerHit", "MarkerBand", "MarkerBudget", "HexLiteral", "CopyPrice",
    "CopyStep", "CopyBudget", "EchoBand", "EchoZeros", "EchoBuild", "DecimalEcho", "SpatialWhole",
    "SpatialExamples", "DecimalSpatial",
)
KEYS = tuple("Spatial."+name for name in (
    "long_again", "long_row", "decimal_row", "decimal_any", "passes", "no_cross", "cap", "retain",
    "span", "clock", "rate", "Follows.gap", "Follows.wall", "Follows.limit", "Follows.finite",
    "exact_offset", "image", "forever", "rigid", "sharp", "binary_exception", "for_three",
    "overlap", "Digits.sums",
))


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def sums(n, base=10):
    check(n > 0 and base >= 2, "invalid start or base")
    digits = []
    while n:
        n, r = divmod(n, base)
        digits.append(r)
    return [a+b for a, b in zip(digits, reversed(digits))]


def step(n, base):
    m, rev = n, 0
    while m:
        m, r = divmod(m, base)
        rev = rev*base+r
    return n+rev


def least(word):
    """Test shifts in order, skipping those missing an eight-symbol prefix."""
    size = len(word)
    block = word[:8]
    if size > 8:
        d = word.find(block, 1)
        while d != -1:
            if word[d:] == word[:-d]:
                return d
            d = word.find(block, d+1)
    for d in range(max(size-7, 1), size):
        if word[d:] == word[:-d]:
            return d
    return size


def examples():
    rows = []
    for base, x, p, e in ((10, 1598, 3, 2), (2, 4924, 5, 6)):
        y = step(x, base)
        a, b = sums(x, base), sums(y, base)
        check((least(bytes(a)), least(bytes(b))) == (p, e), "counterexample periods")
        check(b[p:] != b[:-p], "the old period still works")
        check((p+e == len(b)) if base == 10 else p+e < len(b), "width threshold")
        rows.append(dict(base=base, x=x, y=y, input_sums=a, output_sums=b, periods=[p, e]))
    return rows


def first_mismatch(x, y):
    check(0 < x < y and len(str(x)) < len(str(y)), "different widths required")
    for t in range(4*(len(str(y))-len(str(x)))+1):
        a, b = sums(x), sums(y)
        if a != b[:len(a)]:
            return t
        x, y = step(x, 10), step(y, 10)
    raise AssertionError("violated time bound")


def survey(rows):
    check(len(rows) == 10001, "wrong number of terms")
    x, previous = 196, None
    short = []
    for i, (t, w, p) in enumerate(rows):
        digits = str(x)
        rev = digits[::-1]
        word = bytes(a+b-96 for a, b in zip(digits.encode(), rev.encode()))
        check((i, len(word), least(word)) == (t, w, p), f"period at step {i}")
        if previous is not None and previous+p < w:
            check(word[previous:] == word[:-previous], "period lost")
        if 2*p <= w:
            short.append(t)
        x += int(rev)
        previous = p
    return dict(start=196, steps=10000, short_times=short, columns=["time", "width", "period"],
                minimum_ratio=min(rows, key=lambda r: Fraction(r[2], r[1])),
                longest_proper_border=max(rows, key=lambda r: r[1]-r[2]), final=rows[-1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", type=Path, default=ROOT/"build/native/decimal_spatial")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    run = subprocess.run([args.engine.resolve()], check=True, capture_output=True, text=True)
    rows = [list(map(int, line.split())) for line in run.stdout.splitlines()]
    data = dict(examples=examples(), survey=survey(rows),
                first_mismatches=[[x, y, first_mismatch(x, y)]
                                  for x, y in ((1, 11), (9009, 9009009))])
    store(REPORT, data, args.write)
    print("Checked", len(rows), "terms, the period boundaries and both mismatches.")
    if args.lean:
        with TemporaryDirectory() as d:
            replay(args.write, Path(d))


if __name__ == "__main__":
    main()
