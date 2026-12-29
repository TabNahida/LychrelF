"""Check the five-eighths bound on one-step mergers into every decimal orbit.

Use ordinary addition and direct window counts on short sample trajectories.
The proof for all widths is in formal/DecimalRenewal.lean. With --lean replay
the dependency closure and require both checkers to reject an altered proof.
"""
from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_surge as old  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_renewal.json"
LEAN = ROOT/"results/decimal_renewal_lean.json"
MODULES = old.MODULES[:-1] + (
    "CrowdReach", "CrowdSurvival", "CrowdBalance", "CrowdAllocation", "CrowdRatio",
    "CrowdFifth", "CrowdMaximum", "DecimalRenewal",
)
KEYS = tuple("DecimalRenewal."+name for name in (
    "five_eighths", "conditional", "roots", "supply", "scales", "lower",
    "maximum", "limit_peak", "no_peak", "neighbors", "last_scale", "local_ratio",
    "recurrence", "scaled", "rescale", "stock_total", "partition", "allocation",
    "charged", "debit", "one", "oldest", "births", "excludes", "prepend", "move", "motion",
)) + ("DecimalCrowds.Cost.certificate",)


def verify(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def fits(n, k):
    return 14 <= k <= n and (128*k)**5 * (k-13)**3 < (3*n)**5


def best(n):
    """Largest integer satisfying the strict comparison. Zero means no guarantee."""
    if not fits(n, 14):
        return 0
    lo, hi = 14, n+1
    while lo+1 < hi:
        mid = (lo+hi)//2
        if fits(n, mid):
            lo = mid
        else:
            hi = mid
    check(fits(n, lo) and not fits(n, lo+1), "threshold")
    return lo


def delay(k):
    return (3*k+6)//7


def sample(seed, n):
    """Enumerate all short intervals directly and group marks by their old row."""
    check(len(seed) >= 2*n+2 and n >= 14, "sample size")
    word = seed
    before = []
    births = Counter()
    tips = Counter()
    marks = [dict() for _ in range(n-9)]
    lengths, _ = old.earlier.counts(word, n)
    peak = lengths.count(0)
    for time in range(10*n):
        image = str(int(word)+int(word[::-1]))
        after, _ = old.earlier.counts(image, n)
        peak = max(peak, after.count(0))
        live = 0
        for i, age in enumerate(lengths):
            live = 0 if age else live+1
            for width in range(11, min(live, after[i])+1):
                k = width-11
                births[k] += 1
                tips[k] += after[i] == width
                for h in range(1, delay(k)+1):
                    first = i-width+1 + (2*h//3+2)
                    last = i - (5*h//3+5)
                    for j in range(first, last+1):
                        slot = len(before)-h, j
                        check(marks[k].setdefault(slot, time) == time, "charged twice")
        if len(image) != len(word):
            before.append(lengths)
        word, lengths = image, after

    gain = len(before)
    check(gain >= 2*n, "too few growth steps")
    short = sum(v <= 10 for row in before for v in row)
    check(short <= 11*gain*peak and births[0] <= 5*gain*peak, "initial estimates")
    saved = nontrivial = marked_tips = on_rows = 0
    prefix = [0]
    for k in range(n-10):
        prefix.append(prefix[-1]+births[k])
        check(births[k] == births[k+1]+tips[k], "birth partition")
        r = delay(k)
        bins = Counter()
        for g, j in marks[k]:
            if g >= 0:
                on_rows += 1
                length = before[g][j]
                check(length <= 10+k, "long run at a marked cell")
                if length >= 11:
                    bins[length-11] += 1
        marked_tips += sum(bins.values())
        debit = 0
        for i in range(k):
            end = i+r-delay(i)
            check(end == r+4*i//7, "scale change")
            check(bins[i]+births[end] <= n+births[i], "survivor count")
            debit += births[end]
            nontrivial += births[end] > 0
        saved += debit
        size = len(marks[k])
        check(r*(2*births[k]+k*tips[k]) <= 2*size, "minimum charge")
        check(size+debit <= (k+r)*n+short+prefix[k], "allocation by length")
        check(4*debit >= 7*(prefix[k]-prefix[r]), "rescaled charge")
        check(12*k*births[k]+6*k*k*tips[k]+21*prefix[k] <=
              28*(short+(k+r)*n)+49*prefix[r], "scaled recurrence")

    if peak >= 14:
        m = peak-10
        total = [a+12*gain*peak for a in prefix]
        check(4*total[m] >= gain*3*n, "sweep")
        for k in range(m):
            check(12*k*births[k]+6*k*k*tips[k]+21*total[k] <=
                  49*total[delay(k)], "normalized recurrence")
        winner = 4
        for k in range(5, m+1):
            if total[k]**5*(winner-3)**3 >= total[winner]**5*(k-3)**3:
                winner = k
        check(winner <= 8, "late maximum")
        check(total[m]**5 <= (32*gain*peak)**5*(m-3)**3, "peak bound")
    check(peak > best(n), "growth guarantee")
    return dict(seed=seed, columns=n, gains=gain, peak_active=peak,
                new_windows=sum(births.values()), first_windows=sum(tips.values()),
                marks=sum(map(len, marks)), sampled_marks=on_rows, marked_tips=marked_tips,
                nonzero_debits=nontrivial, debits=saved)


def coefficients(sign):
    """Coefficients in d=u-6 of the integer remainder for a neighbour."""
    from math import comb
    # Multiply the polynomials directly, independently of the Lean expansions.
    def power(poly, n):
        result = [1]
        for _ in range(n):
            out = [0]*(len(result)+len(poly)-1)
            for i, v in enumerate(result):
                for j, x in enumerate(poly):
                    out[i+j] += v*x
            result = out
        return result

    positive = power([3600+360*sign-11, 1200+60*sign, 100], 5)
    for i in range(8):
        for j in range(4):
            positive[i+j] -= 100**5 * comb(7, i)*6**(7-i) * comb(3, j)*(6+sign)**(3-j)
    check(all(v >= 0 for v in positive) and positive[0] > 0, "polynomial coefficients")
    return positive


def report():
    check(602**5*7**3 >= 1000**5*3**3 and 49*602 < 21000+7200+1320, "peak gap")
    for j in range(4, 9):
        check((12+5*j)**5 <= 32**5*(j-3)**3, "small scales")
    for s in range(2, 257):
        check(fits(43*s**8, s**5), "power bound")
    samples = ["1"+"0"*65, "9"*66, old.example([1]+[9]*32),
               old.example([10, 1]+[4, 5]*15+[0]), old.example([18]+[9]*30+[18, 0]),
               old.example([1]+[4, 4, 14, 14]*8)]
    examples = [sample(x, 32) for x in samples]
    scales = []
    for p in (6, 8, 9, 10, 11, 12, 15, 20, 30, 40, 60, 100):
        n = 10**p
        scales.append(dict(columns=n, width=2*n+2, horizon=10*n+2,
                           three_fifths=old.best(n)-3, five_eighths=best(n)-3))
    return dict(minus=coefficients(-1), plus=coefficients(1),
                samples=examples, scales=scales)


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
