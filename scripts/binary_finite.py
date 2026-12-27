"""Sharp finite overlap in binary, including lengths that also allow infinite repetition."""

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import binary_patterns as patterns, strip_periods as strips, proof_replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402
from scripts import binary_loops as loops  # noqa: E402

MODULES = (*loops.MODULES, "BitPrefix", "BitFrozen", "BitThree", "BitTrim", "BitEnds",
           "BitMaximal", "BitCeilings", "BitComplete", "BitTies")
KEYS = ["Ribbon.Binary.Limit."+name for name in (
    "complete", "tallyFinite", "fixedWords", "smallPeak", "forceLeast", "shorterPeriod",
    "extremal", "census", "bounded", "tooFar", "atPeak", "terminal", "cut", "filter",
    "evenFront", "threeAlt", "oddFront", "mod3", "fit", "beyond",
)] + ["Ribbon.Binary.Loop.evenCriterion", "Ribbon.Binary.Loop.oddTest",
      "Ribbon.Binary.Four.locations"]
LEAN = ROOT/"results/binary_finite_lean.json"
REPORT = ROOT/"results/binary_finite.json"


def peak(v):
    """High words are specified with v digits. A proper divisor period is allowed."""
    check(v >= 1, "positive period")
    if v <= 3:
        return 4
    if v % 6 in (1, 5):
        return 4*v
    return 3*v-(6 if v % 2 else 4 if v % 6 == 2 else 2)


def ties(v):
    """Number of high words at the finite peak for the fixed low word 01."""
    check(v >= 1, "positive period")
    if v <= 3:
        return 1
    if v % 6 in (1, 5):
        return patterns.count(v)//2
    return 2 if v % 2 else 1


def select(v, index):
    """Pick one of both low phases and return a carry state that realizes the peak."""
    h = ties(v)
    check(0 <= index < 2*h, "index")
    if v >= 5 and v % 6 in (1, 5):
        return patterns.select(v, index)
    a, i = divmod(index, h)
    if v <= 3:
        word = "1"*v
    elif v % 2:
        word = "01"*((v-7)//2)+"0"+("010100", "011010")[i]
    else:
        suffix = "0101" if v % 6 == 2 else "01"
        word = "10"*((v-len(suffix))//2)+suffix
    x, y = (a, 1-a), tuple(int(c) ^ a for c in word)
    check(len(y) == v, "word length")
    m = peak(v)
    states = [p for p in range(4) if strips.trace(2, x, y, divmod(p, 2), m)]
    check(bool(states), "no initial state")
    return x, y, states[0]


def integer(v, index):
    x, y, p = select(v, index)
    if v > 3:
        return patterns.integer(x, y, p, peak(v))
    # Small lengths all use a constant high word.
    n = (47076, 38928)[index]
    w = strips.digits(2, n)
    out = strips.digits(2, n+strips.value(2, w[::-1]))
    check(out[3:7] == (y[0],)*4 and out[::-1][3:7] == x*2, "small sum")
    return w, out


def verify(v, i):
    x, y, p = select(v, i)
    m = peak(v)
    check(len(y) == v and strips.trace(2, x, y, divmod(p, 2), m), "short witness")
    check(not any(strips.trace(2, x, y, divmod(t, 2), m+1) for t in range(4)), "one more pair")
    if v > 3:
        check(m > 2*v and strips.primitive(y), "high period")
    w, out = integer(v, i)
    check(len(w) == len(out) == 2*m+8, "placement")
    return x, y


def report():
    data = json.loads(loops.REPORT.read_text())
    check(data["through"] == 24 and len(data["rows"]) == 24, "exhaustion bound")
    jobs = 0
    for v, row in enumerate(data["rows"], 1):
        h, m = ties(v), peak(v)
        full = [verify(v, i) for i in range(2*h)]
        check(len(set(full)) == 2*h, "duplicate at the boundary")
        first = min(strips.value(2, y) for x, y in full if x == (0, 1))
        check(row[0] == v and row[3:6] == [m, h, first], "native maximum")
        if v >= 4 or v == 1:
            check(row[6:] == row[3:6], "native primitive maximum")
        else:
            check(row[6:] == [-1, 0, 0], "small lengths have no primitive finite obstruction")
        jobs += len(full)
    sample = []
    for v in (25, 32, 39, 63, 98, 100, 121, 299, 600, 601, 602, 603, 604):
        h = ties(v)
        for i in sorted({0, h-1, h, 2*h-1}):
            verify(v, i)
            jobs += 1
        sample.append([v, peak(v), h])
    return dict(through=24, native_words=data["words"], integers=jobs,
                columns=["period", "max_pairs", "ties_with_low_01"], examples=sample)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    p.add_argument("--lean", action="store_true")
    args = p.parse_args()
    result = report()
    store(REPORT, result, args.write)
    print("Verified", result["integers"], "ordinary sums against the finite ceiling")
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)
        print("Replayed", proof["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
