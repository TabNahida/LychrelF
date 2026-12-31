"""Classify ten growth bits with and without a palindromic first output."""

from __future__ import annotations

import argparse
from collections import defaultdict
import re
import subprocess
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.return_seeds import check, store  # noqa: E402

from scripts.decimal_gauge import representatives, literals  # noqa: E402

LEAN = ROOT / "results/decimal_outlook_lean.json"
REPORT = ROOT / "results/decimal_outlook.json"
MODULES = (
    "CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "MiddleDigits", "MiddleFlat",
    "MiddleGrowth", "MiddleDefect", "MiddleBound", "MaximumWord", "MaximumFactor", "MaximumTime",
    "MaximumSplit", "MaximumCross", "GuardColumns", "GuardStep", "GuardReference", "GuardTime",
    "GuardFirst", "GuardCopy", "CopyColumns", "GaugeColumns", "HexLiteral", "GaugeGrowth",
    "GaugeWords", "LookTen", "LookTriple", "MarkerHit", "LookPal", "DecimalOutlook",
)
KEYS = tuple("DecimalRead."+name for name in (
    "contains", "ten_count", "exact10", "exact_miss", "visit_in", "exact_visit", "visit_count",
    "difference", "gain_hit", "gain_hit_sharp",
))


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)

WORD53 = "10101001010100101000100010101001001110000111000110000"


def measure(x, steps=10):
    """Read the growth word and the palindrome flag of the first output."""
    check(x > 0 and steps > 0, "positive input and length required")
    w = 0
    for i in range(steps):
        digits = str(x)
        x += int(digits[::-1])
        output = str(x)
        if i == 0:
            hit = output == output[::-1]
        w = (w << 1) + (len(output) > len(digits))
    return w, hit


def by_pairs():
    data = defaultdict(lambda: [0]*4)
    for length in range(1, 8):
        total = 0
        for x, copies in representatives(length):
            w, hit = measure(x)
            row = data[w]
            row[hit] = min(row[hit] or x, x)
            row[2+hit] += copies
            total += copies
        check(total == 9*10**(length-1), "multiplicities")
    return [(w, *data[w]) for w in sorted(data)]


def loose_words():
    """Forward recursion. Allow either high carry from the third column."""
    current = {(a, b, 0) for a in range(1, 19) for b in range(19)}
    for _ in range(10):
        after = set()
        for a, b, w in current:
            for h in (0, 1):
                high = a + (b+h >= 10)
                gain = high >= 10
                c = a % 10 + (1 if gain else high)
                d = (b+(a >= 10)) % 10 + (high % 10 if gain else (b+h) % 10)
                after.add((c, d, 2*w+gain))
        current = after
    return {w for _, _, w in current}


def masks(name):
    source = (ROOT/"formal"/(name+".lean")).read_text()
    return [int(s, 16) for s in re.findall(r": Nat := 0x([a-f0-9]+)", source)]


def verify(rows):
    check(rows == by_pairs(), "C++ counts or minima disagree")
    words = {r[0] for r in rows}
    hits = {w for w, _, y, *_ in rows if y}
    check(len(words) == 208 and len(hits) == 68 and all(r[1] for r in rows), "coverage")
    loose = loose_words()
    check(loose == words | {656, 663}, "two-pair test")
    check({w for w in hits if w >= 512} == {554}, "growth with a visit")
    check(measure(29, 11) == (1109, True) and measure(209, 11) == (1108, True), "sharpness")
    a, b, c = (sum(1 << w for w in s) for s in (words, loose, hits))
    check(masks("LookTen") == [a, b] and masks("LookPal") == [c], "acceptance masks")
    pairs = [sum(row[k] << (23*row[0]) for row in rows) for k in (1, 2)]
    check(literals("DecimalOutlook") == ([], pairs), "witness literals")
    phases = []
    for i in range(len(WORD53)):
        w = int((WORD53*2)[i:i+10], 2)
        check(w in words, "missing local record")
        if w in hits:
            phases.append(i)
    return dict(words=len(words), with_visit=len(hits), two_pair_extras=sorted(loose-words),
                by_length=[[k, len({w >> (10-k) for w in words}), len({w >> (10-k) for w in hits})]
                           for k in range(1, 11)],
                period53=WORD53, compatible_phases=phases,
                columns=["growth", "least_miss", "least_hit_or_zero", "miss_count", "hit_count"],
                table=[[f"{w:010b}", *values] for w, *values in rows])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", type=Path, default=ROOT/"build/native/decimal_outlook")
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
