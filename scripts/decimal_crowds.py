"""Check the multiscale bound on mergers into decimal trajectories.

The universal assertion is in formal/DecimalCrowds.lean. These small checks
use ordinary integer addition and direct run lengths, including the parts
of runs that extend beyond the measurement rectangle.
"""
from __future__ import annotations

import argparse
from math import isqrt
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_crowds.json"
LEAN = ROOT/"results/decimal_crowds_lean.json"


def enough(n, k):
    """The exact power test for at least k+1 active positions."""
    check(n > 0 and k > 0, "positive sizes required")
    return k < n and (11*k-1)**10*(12*k)**11 < 10**10*(n-k)**11


def guaranteed(n):
    """Return the largest k passing the power test, or 0 if none."""
    lo, hi = 0, n
    while lo+1 < hi:
        mid = (lo+hi)//2
        if enough(n, mid):
            lo = mid
        else:
            hi = mid
    check((not lo or enough(n, lo)) and not enough(n, hi), "threshold")
    return lo


def counts(word, n):
    check(len(word) >= 2*n+2 and n > 0, "overlapping ends")
    tape = [int(x)+int(y) for x, y in zip(word, reversed(word))]
    tail = [0]*n
    whole = [0]*n
    i = 0
    while i < n:
        x = tape[i]
        if x in (0, 18):
            j = i+1
            while j < len(tape) and tape[j] == x:
                j += 1
            for z in range(i, min(n, j)):
                tail[z], whole[z] = z-i+1, j-i
            i = j
        else:
            i += 1
    return tail, whole


def sample(word, n):
    """Check the spatial and temporal counts directly on every prefix."""
    seed = word
    edge = [[0]*n for _ in range(n+1)]
    cold = [[0]*n for _ in range(n+1)]
    short = [0]*(n+1)
    peak = first = 0
    for t in range(10*n):
        d, w = counts(word, n)
        if d.count(0) > peak:
            peak, first = d.count(0), t
        for l in range(n+1):
            short[l] += sum(v <= l for v in d)
            r = l//2+1
            for j in range(n):
                edge[l][j] += int(d[j] == l+1)
                cold[l][j] += int(w[j] <= l)
            for j in range(l, n):
                check(r * edge[l][j] <= 5*(r+cold[l][j-l//2]), "column charge")
            e = sum(edge[l])
            u = sum(cold[l])
            check(u+l*e <= short[l], "overlap in row charges")
            check(11*l*e <= 10*short[l]+5*l*n, "budget")
            if l:
                check(short[l] == short[l-1]+sum(edge[l-1]), "wrong run counts")
                g = max(0, short[l]-5*l*n)
                check(10**10*g**11 <= (11*l-1)**10*(6*short[0])**11, "energy")
        word = str(int(word)+int(word[::-1]))
    check(peak > guaranteed(n), "too few active positions")
    return dict(seed=seed, columns=n, rows=10*n, max_active=peak, first_peak=first,
                active_cells=short[0], end_counts=short, uncovered=[sum(z) for z in cold])


def scale(n):
    # Both results apply within 10*n+2 steps when w >= 2*n+2.
    return dict(columns=n, initial_width=2*n+2, horizon=10*n+2,
                square_bits=isqrt(2*n-1)-3, power_bits=guaranteed(n)-3)


def report():
    for s in range(1, 101):
        check(enough(15*s**21, s**11), "parametric corollary")
    cases = [("1"+"0"*33, 16), ("9"*66, 32), ("196"+"0"*60+"196", 32),
             ("99"*5+"0"*9+"9"*34+"0"*9+"9"*10, 35), ("45"*25, 24)]
    return dict(scales=[scale(10**i) for i in (4, 6, 10, 20, 30, 40, 60, 100)],
                samples=[sample(x, n) for x, n in cases])


def proof(write=False):
    from scripts import proof_replay as pr
    modules = ("CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "MiddleDigits",
               "ColumnTape", "RunCertificate", "PowerBases", "PowerAncestors", "PowerCount",
               "EvenEntrance", "PositiveSteps", "DecimalStretches", "DecimalIntervals",
               "DecimalSupply", "DecimalSplits", "DecimalRoots", "CrowdCount", "CrowdBlocks",
               "CrowdAges", "CrowdColumns", "CrowdRows", "CrowdBudget", "CrowdHarvest",
               "DecimalCrowds")
    keys = ("stronger", "batch", "conditional", "timescale", "scales", "energy", "budget",
            "ratio", "columns", "rows", "cleared", "latest", "exclusion", "retreat",
            "shrink", "history", "stretches", "obtainMany")
    with TemporaryDirectory() as tmp:
        report = pr.verify(Path(tmp), modules, ["DecimalCrowds."+k for k in keys])
    report["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                        for m in modules}
    store(ROOT/"results/decimal_crowds_lean.json", report, write)
    print("Replayed", report["declarations_checked"], "declarations")



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    data = report()
    store(REPORT, data, args.write)
    print("Checked", len(data["samples"]), "rectangles and", len(data["scales"]), "scales")
    if args.lean:
        proof(args.write)


if __name__ == "__main__":
    main()
