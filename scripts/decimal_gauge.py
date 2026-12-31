"""Replay the decimal width and end-digit decoders and their sharp examples."""

from __future__ import annotations

import argparse
from collections import defaultdict
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.return_seeds import check, store  # noqa: E402

LEAN = ROOT / "results/decimal_gauge_lean.json"
REPORT = ROOT / "results/decimal_gauge.json"
MODULES = (
    "CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "MiddleDigits",
    "MiddleFlat", "MiddleGrowth", "MiddleDefect", "MiddleBound", "MaximumWord",
    "MaximumFactor", "MaximumTime", "MaximumSplit", "MaximumCross", "GuardColumns",
    "GuardStep", "GuardReference", "GuardTime", "GuardFirst", "GuardCopy", "CopyColumns",
    "GaugeColumns", "GaugeTrace", "GaugeLeading", "HexLiteral", "GaugeGrowth",
    "GaugeWords", "GaugeOrbit", "DecimalGauge",
)
KEYS = tuple("DecimalRead."+name for name in (
    "growth_sum", "gain", "read", "exact9", "count", "realized", "split_iff", "splits",
    "growth_last", "growth_first", "leading_sum", "leading_last", "leading_gain",
    "last_first", "last_sum", "last_growth", "sum_growth", "same_period", "ends_period",
    "exact_onset", "width_ends", "eventual", "growth_eight", "growth_nine", "leading_six",
    "leading_nine", "last_two", "last_one", "loss",
))


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def orbit(n, steps=10):
    """Digits of each input and the growth of the corresponding output."""
    check(n > 0, "a start must be positive")
    rows = []
    for _ in range(steps):
        s = str(n)
        n += int(s[::-1])
        h, l = int(s[0]), int(s[-1])
        rows.append((int(len(str(n)) > len(s)), h, l, h+l))
    return tuple(zip(*rows))


def prefix_table():
    """Keep sets of initial sums. The carry into the second pair is free."""
    masks = [[1]*19 for _ in range(19)]
    for k in range(9):
        layer = [[0]*19 for _ in range(19)]
        for a in range(1, 19):
            for b in range(19):
                for h in (0, 1):
                    e, upper = divmod(b+h, 10)
                    growth, first = divmod(a+e, 10)
                    low_carry, units = divmod(a, 10)
                    next_a = units + (1 if growth else first)
                    next_b = (b+low_carry) % 10 + (first if growth else upper)
                    layer[a][b] |= masks[next_a][next_b] << (growth << k)
        masks = layer
        if k == 3:
            packed = [sum(z << (16*i) for i, z in enumerate(row)) for row in masks[1:]]
    outer = []
    sums = {}
    for a in range(1, 19):
        words = 0
        for z in masks[a]:
            words |= z
        outer.append(words)
        for w in range(512):
            if (words >> w) & 1:
                check(w not in sums, "ambiguous nine-bit word")
                sums[w] = a
    return dict(sorted(sums.items())), packed, outer


def representatives(width):
    """Least input and multiplicity of each complete opposite-sum profile."""
    check(width >= 1, "empty decimal word")

    def descend(i, x, multiplicity):
        j = width-1-i
        if i > j:
            yield x, multiplicity
        elif i == j:
            # A centre digit is used twice in the sum but only once in x.
            for d in range(int(i == 0), 10):
                yield x+d*10**i, multiplicity
        else:
            for a in range(int(i == 0), 19):
                lo, hi = max(int(i == 0), a-9), min(9, a)
                yield from descend(i+1, x+lo*10**j+(a-lo)*10**i, multiplicity*(hi-lo+1))

    yield from descend(0, 0, 1)


def by_pairs():
    """Group the 9,999,999 inputs by opposite sums, with exact multiplicities."""
    first, counts = {}, defaultdict(lambda: [0]*7)
    for width in range(1, 8):
        for x, multiplicity in representatives(width):
            g, _, _, _ = orbit(x, 9)
            word = int("".join(map(str, g)), 2)
            counts[word][width-1] += multiplicity
            first[word] = min(x, first.get(word, x))
    for i in range(7):
        check(sum(row[i] for row in counts.values()) == 9*10**i, "incomplete width")
    return first, counts


def literals(name):
    source = (ROOT/"formal"/(name+".lean")).read_text()
    return ([int(s, 16) for s in re.findall(r"=> 0x([a-f0-9]+)", source)],
            [int(s, 16) for s in re.findall(r'bigHex% "([a-f0-9]+)"', source)])


def sharpness():
    # Columns in orbit are growth, high digit, units and outer sum.
    cases = (
        (549, 609, 0, 8, 3, 0), (549, 609, 0, 8, 2, 1),
        (126, 156, 0, 9, 1, 1), (10, 10989, 1, 6, 0, 0),
        (100311, 1901590, 1, 9, 2, 0), (100311, 1901590, 1, 9, 3, 0),
        (18, 158, 2, 2, 0, 0), (18, 158, 3, 1, 0, 0),
        (10, 20, 2, 1, 1, 0), (10, 20, 2, 1, 3, 0),
    )
    for x, y, f, n, t, i in cases:
        a, b = orbit(x), orbit(y)
        check(a[f][:n] == b[f][:n] and a[t][i] != b[t][i], "failed sharp example")


def verify(rows):
    sums, middle, outer = prefix_table()
    first, counts = by_pairs()
    check(len(sums) == 142 and first.keys() == sums.keys(), "coverage")
    expected = [(w, a, first[w], *counts[w]) for w, a in sums.items()]
    check(rows == expected, "C++ and integer runs disagree")
    decode = sum(a << (5*w) for w, a in sums.items())
    sample = sum(x << (23*w) for w, x in first.items())
    check(literals("GaugeGrowth") == (middle+outer, [decode]), "decoder literals")
    check(literals("GaugeWords") == ([], [sample]), "sample literals")
    sharpness()
    splits = {f"{i:08b}": [sums[2*i], sums[2*i+1]]
              for i in range(256) if 2*i in sums and 2*i+1 in sums and sums[2*i] != sums[2*i+1]}
    check([int(k, 2) for k in splits] == [21, 36, 138, 164], "eight-step splits")
    return dict(words=len(rows), ambiguous_eight=splits,
                covered_through_width=[sum(x < 10**i for x in first.values()) for i in range(1, 8)],
                columns=["growth", "sum", "least_start"]+["width_"+str(i) for i in range(1, 8)],
                table=[[f"{w:09b}", *values] for w, *values in rows])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", type=Path, default=ROOT/"build/native/decimal_gauge")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    run = subprocess.run([args.engine.resolve()], check=True, capture_output=True, text=True)
    rows = [tuple(map(int, line.split())) for line in run.stdout.splitlines()]
    data = verify(rows)
    store(REPORT, data, args.write)
    print(f"Checked {len(rows)} words on all starts of width at most seven.", flush=True)
    if args.lean:
        with TemporaryDirectory() as d:
            replay(args.write, Path(d))


if __name__ == "__main__":
    main()
