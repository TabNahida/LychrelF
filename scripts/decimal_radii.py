"""Check the twelve-nineteenths estimate on roots entering a decimal orbit.

Use actual integers for the trajectories. Enumerate all birth lengths at
each scale independently of the paired lower bound. With --lean recheck
the physical and counting lemmas and reject a deliberately altered proof.
"""
from __future__ import annotations

import argparse
from collections import Counter
from math import comb
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_renewal as prior  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_radii.json"
LEAN = ROOT/"results/decimal_radii_lean.json"
MODULES = prior.MODULES + (
    "CrowdRadii", "CrowdPairing", "CrowdTwelfth", "CrowdCrest", "DecimalRadii",
)
KEYS = tuple("DecimalRadii."+name for name in (
    "twelve_nineteenths", "conditional", "roots", "supply", "power", "maximum",
    "limit_peak", "small_scale", "slope", "tangent", "recurrence", "lower", "partial_sum",
    "pair", "scales", "single_level", "upper",
)) + tuple("DecimalRenewal."+name for name in (
    "flexible", "unique_cell", "mixed", "excludes", "stock_total", "lower",
)) + ("DecimalCrowds.Cost.certificate",)


def verify(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def fits(n, k):
    return 14 <= k < n and (128*k)**12 * (k-13)**7 < (3*n)**12


def best(n):
    """Largest K for the strict test, or zero if the test gives no result."""
    if not fits(n, 14):
        return 0
    lo, hi = 14, n
    while hi > lo+1:
        m = (lo+hi)//2
        if fits(n, m):
            lo = m
        else:
            hi = m
    check(fits(n, lo) and not fits(n, lo+1), "threshold")
    return lo


def tangent():
    """Expand (12u+7)^12 - 12^12 u^5 (u+1)^7 in increasing powers of u."""
    c = [comb(12, j)*12**j*7**(12-j) for j in range(13)]
    for j in range(8):
        c[5+j] -= 12**12*comb(7, j)
    check(min(c) == 0 and min(c[:11]) > 0 and c[11:] == [0, 0], "slope comparison")
    return c


def half(k):
    return k-k//2+1


def inspect(seed, n):
    """Record births and the final row before every increase in width."""
    check(n >= 14 and seed.isdecimal() and seed[0] != "0" and len(seed) >= 2*n+2,
          "sample size")
    word = seed
    rows, events = [], []
    c, first = Counter(), Counter()
    tail, _ = prior.old.earlier.counts(word, n)
    peak = tail.count(0)
    for time in range(10*n):
        image = str(int(word)+int(word[::-1]))
        after, _ = prior.old.earlier.counts(image, n)
        peak = max(peak, after.count(0))
        live = 0
        for j in range(n):
            live = 0 if tail[j] else live+1
            for width in range(11, min(live, after[j])+1):
                i = width-11
                c[i] += 1
                first[i] += after[j] == width
                events.append((time, len(rows), j, i))
        if len(image) > len(word):
            rows.append(tail)
        word, tail = image, after
    return rows, events, c, first, peak


def count_marks(events, k):
    """Count a slot once even when different lengths have claimed it."""
    claims = {}
    fixed = set()
    horizon = prior.delay(k)
    for time, g, right, i in events:
        if i > k:
            continue
        for h in range(max(1, horizon-prior.delay(i)), horizon+1):
            start = right-10-i + 2*h//3+2
            stop = right - (5*h//3+5)
            for j in range(start, stop+1):
                cell = g-h, j
                check(claims.setdefault(cell, (time, h)) == (time, h), "collision")
                if i == k:
                    fixed.add(cell)
    return claims, len(fixed)


def sample(seed, n):
    rows, events, c, first, peak = inspect(seed, n)
    gain = len(rows)
    short = sum(v <= 10 for row in rows for v in row)
    check(gain >= 2*n and short <= 11*gain*peak, "initial counts")
    prefix = [0]
    fixed = total = on_rows = 0
    for k in range(n-10):
        prefix.append(prefix[-1]+c[k])
        check(c[k] == c[k+1]+first[k], "birth difference")
        claims, old_count = count_marks(events, k)
        fixed += old_count
        total += len(claims)
        levels = Counter(h for _, h in claims.values())
        bins = Counter()
        for g, j in claims:
            if g >= 0:
                on_rows += 1
                d = rows[g][j]
                check(d <= 10+k, "occupied cell")
                if d >= 11:
                    bins[d-11] += 1
        r = prior.delay(k)
        for i in range(k):
            check(bins[i]+c[r+4*i//7] <= n+c[i], "survivor bound")
        check(28*len(claims)+21*prefix[k] <=
              28*(short+(k+r)*n)+49*prefix[r], "upper bound")
        b = []
        for s in range(k):
            i = max(s, k-s)
            b.append(c[i]+(i-s)*first[i])
        for j in range(3*k):
            check(b[j//3] <= levels[j//7+1], "individual radius")
        check(3*sum(b) <= 7*len(claims), "rescaling")
        if k < 4:
            continue
        a = half(k)
        check(4*(prefix[k+1]-prefix[a]) <= sum(b)+2*(k//2)*c[k+1], "paired sum")
        check(12*prefix[k] <= 7*len(claims)+12*prefix[a]+3*(k-4)*c[k], "lower bound")
        if k <= peak-10:
            check(69*prefix[k] <= 48*prefix[a]+49*prefix[r]+12*(k-4)*c[k]+336*gain*peak,
                  "normalized recurrence")
    if peak >= 14:
        y = [f+12*gain*peak for f in prefix]
        m = peak-10
        winner = 4
        for j in range(5, m+1):
            if y[j]**12*(winner-3)**7 >= y[winner]**12*(j-3)**7:
                winner = j
        check(winner <= 7, "late maximum")
        check(3*gain*n <= 4*y[m] and y[m]**12 <= (32*gain*peak)**12*(m-3)**7,
              "endpoint bound")
    check(peak > best(n), "growth guarantee")
    return dict(seed=seed, columns=n, gains=gain, peak_active=peak,
                new_windows=len(events), fixed_marks=fixed, variable_marks=total,
                variable_marks_on_sampled_rows=on_rows)


def report():
    check(10000**12 <= 6675**12*2**7 and 10000**12*3**7 <= 6101**12*7**7
          and 48*6675+49*6101+70000 < 690000, "peak gap")
    for j in range(4, 8):
        check((12+5*j)**12 <= 32**12*(j-3)**7, "small scales")
    for s in range(2, 257):
        check(fits(43*s**19, s**12), "power family")
    examples = [prior.old.example(q) for q in (
        [1]+[9]*32, [10, 1]+[4, 5]*15+[0], [18]+[9]*30+[18, 0],
        [1]+[4, 4, 14, 14]*8, [10]+[4, 5]*16, [1]+[5, 4]*16)]
    samples = [sample(seed, 32) for seed in examples]
    for q in ([1]+[9]*25+[0, 1]+[4, 5]*14+[1, 0]+[4, 4, 14, 14]*6+[2],
              [10, 1]+[9]*19+[1, 0]+[4, 4, 14, 14]*6+[1, 4]+[9]*16+[2]):
        samples.append(sample(prior.old.example(q), len(q)-1))
    check(any(d["variable_marks"] > d["fixed_marks"] for d in samples), "no new marks")
    scales = []
    for p in (6, 8, 9, 10, 11, 12, 15, 20, 30, 40, 60, 100):
        n = 10**p
        scales.append(dict(columns=n, width=2*n+2, horizon=10*n+2,
                           five_eighths=prior.best(n)-3, twelve_nineteenths=best(n)-3))
    return dict(tangent=tangent(), samples=samples, scales=scales)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    data = report()
    store(REPORT, data, args.write)
    print("Checked", len(data["samples"]), "orbits and", len(data["scales"]), "scales.")
    if args.lean:
        with TemporaryDirectory() as tmp:
            verify(args.write, Path(tmp))


if __name__ == "__main__":
    main()
