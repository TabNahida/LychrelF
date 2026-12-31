"""Check two equal-width realizations of any finite decimal growth record."""

from __future__ import annotations

import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.return_seeds import check, store  # noqa: E402

LEAN = ROOT / "results/decimal_echo_lean.json"
REPORT = ROOT / "results/decimal_echo.json"
MODULES = (
    "CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "MiddleDigits", "MiddleFlat",
    "MiddleGrowth", "MiddleDefect", "MiddleBound", "MaximumWord", "MaximumFactor", "MaximumTime",
    "MaximumSplit", "MaximumCross", "GuardColumns", "GuardStep", "GuardReference", "GuardTime",
    "GuardFirst", "GuardCopy", "CopyColumns", "GaugeColumns", "MarkerHit", "MarkerBand",
    "MarkerBudget", "HexLiteral", "CopyPrice", "CopyStep", "CopyBudget", "EchoBand", "EchoZeros",
    "EchoBuild", "DecimalEcho",
)
KEYS = tuple("DecimalEcho."+name for name in (
    "two_runs", "remove_visits", "safe", "tracking", "Tracks.lengths", "Tracks.no_hit",
    "Double.transfer", "Double.advance", "Double.later", "Double.tracks", "zero_middle",
    "nine_middle", "make", "digits_of",
))


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def lift(x, t, extra=0):
    """Choose a common starting width. The second middle ends in one eight."""
    check(x > 0 and t >= 0 and extra >= 0, "invalid start, time, or extra length")
    k = (3*t+10)//5
    m = (3*t+10)//4+1+extra
    padded = "0"*k
    return tuple(int(f"{x}{padded}{mid}{padded}{x}") for mid in ("0"*m, "9"*(m-1)+"8"))


def run(x, t, extra=0):
    a, b = starts = lift(x, t, extra)
    first, gap = x, len(str(a))-len(str(x))
    widths, hits, previous = [], [], 0
    for i in range(t+1):
        r, s, u = map(str, (x, a, b))
        if i:
            widths.append(str(len(r)-previous))
        if r == r[::-1]:
            hits.append(i)
        check(len(s) == len(u) == gap+len(r), "width mismatch")
        for y in (s, u):
            check(y.startswith(r) and y.endswith(r), "copy failure")
        check((s == s[::-1]) == (r == r[::-1]), "lost original palindrome record")
        check(u != u[::-1], "unexpected visit")
        previous = len(r)
        x, a, b = x+int(r[::-1]), a+int(s[::-1]), b+int(u[::-1])
    return dict(reference=first, additions=t, extra_digits=extra, copies=list(starts),
                width=len(str(starts[0])), growth="".join(widths),
                reference_and_zero_visits=hits, band_visits=[])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    rows = [run(x, t, r) for x, t, r in (
        (1, 4, 0), (10, 8, 1), (10000, 52, 0), (196, 53, 0), (10989, 64, 5),
    )]
    store(REPORT, rows, args.write)
    print("Verified", len(rows), "pairs of equal-width lifts.")
    if args.lean:
        with TemporaryDirectory() as d:
            replay(args.write, Path(d))


if __name__ == "__main__":
    main()
