"""Independent counts for the 25/39 exponent on arbitrary decimal orbits.

Construct the actual rows by integer addition. For the matching check
use only a displacement bound at each future row. This includes every
permitted Lean witness and may count additional debits.
"""
from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_renewal as prior, decimal_radii as radii  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_lifespan.json"
LEAN = ROOT/"results/decimal_lifespan_lean.json"
MODULES = prior.MODULES + (
    "CrowdTrace", "CrowdOffsets", "CrowdShares", "CrowdPlacement", "CrowdBook",
    "CrowdDisjoint", "CrowdMatch", "CrowdPower", "DecimalLifespan",
)
KEYS = tuple("DecimalLifespan."+name for name in (
    "orbit_roots_25_39", "conditional", "roots", "supply", "power", "bound", "comparison",
    "recurrence", "net", "packing", "disjoint", "blocks", "matched", "fixed_layer",
    "unique_rank", "estimate", "weighted", "paid_total", "buy", "residual", "deduct",
    "receipts", "traced", "debit_saved", "left_step",
)) + ("DecimalRenewal.lower", "DecimalCrowds.Cost.certificate")


def verify(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def fits(n, k):
    return 15 <= k < n and (148*k)**25*(k-14)**14 < (3*n)**25


def best(n):
    """Largest K for the strict test, or zero if the test gives no result."""
    if not fits(n, 15):
        return 0
    lo, hi = 15, n
    while hi > lo+1:
        m = (lo+hi)//2
        if fits(n, m):
            lo = m
        else:
            hi = m
    check(fits(n, lo) and not fits(n, lo+1), "threshold")
    return lo


def knee(k):
    return (3*k+23)//10


def cut(k, j):
    return max(0, k-3-7*j//3)


def end_runs(word):
    """Return the lengths of extreme runs starting at each position."""
    q = [int(x)+int(y) for x, y in zip(word, reversed(word))]
    out = {}
    i = 0
    while i < len(q):
        if q[i] not in (0, 18):
            i += 1
            continue
        j = i+1
        while j < len(q) and q[j] == q[i]:
            j += 1
        if j-i >= 11:
            out[i] = j-i-11
        i = j
    return out


def trace(seed, n):
    """List maximal newborn intervals, truncated at the edge of the sample.
    Future tips are allowed anywhere in the full row.
    """
    check(n >= 15 and len(seed) >= 2*n+2 and seed.isascii() and seed.isdecimal()
          and seed[0] != "0", "sample size")
    word = seed
    gains = 0
    starts, tips, widths, sampled = [], [], [], []
    before = prior.old.earlier.counts(word, n)[0]
    peak = before.count(0)
    for t in range(10*n):
        image = str(int(word)+int(word[::-1]))
        intervals = end_runs(image)
        for a, L in intervals.items():
            L = min(L, n-11-a)
            if L >= 0 and not any(before[a:a+11+L]):
                starts.append((t, gains, a, L))
        if len(image) > len(word):
            sampled.append(before)
            gains += 1
        tips.append(intervals)
        widths.append(gains)
        before = prior.old.earlier.counts(image, n)[0]
        peak = max(peak, before.count(0))
        word = image
    # Continue until the latest requested persistence test can be decided.
    cap = max((widths[t]+L for t, _, _, L in starts), default=0)
    while gains < cap:
        image = str(int(word)+int(word[::-1]))
        gains += len(image) > len(word)
        tips.append(end_runs(image))
        widths.append(gains)
        word = image

    def age(t, a, r, bound):
        h = 0
        for u in range(t, len(tips)):
            g = widths[u]-widths[t]
            if not any(a <= b <= a+5*g//3+5 and level >= r for b, level in tips[u].items()):
                break
            h = g
            if h >= bound:
                break
        return h

    births = [(t, g, a, L, [age(t, a, r, L-r) for r in range(L+1)]) for t, g, a, L in starts]
    return births, sampled, peak


def match(births, k):
    """Check the injection, including different sources at one width."""
    horizon = 3*k//7
    cells, misses = {}, Counter()
    pending = backed = total = 0

    def use(g, h, a, t):
        cell = g-h, a
        check(cell not in cells, "overlapping marks")
        cells[cell] = t

    for time, g, a, L, ages in births:
        for h in range(1, horizon+1):
            for i in range(k, L+1):
                use(g, h, a+10+i-(5*h//3+5), time)
                backed += 1
        for r in range(min(k, L+1)):
            for j in range(max(0, horizon-prior.delay(r))):
                if r+j > L:
                    continue
                if L < cut(k, j):
                    misses[j] += 1
                if j > ages[r]:
                    continue
                total += 1
                if L >= cut(k, j):
                    h = horizon-prior.delay(r)-j
                    pad = 4 if h == 1 else 2*h//3+2
                    check(1 <= h <= horizon and r+pad+5*h//3+5 <= 10+L,
                          "insufficient margin")
                    use(g, h, a+r+pad, time)
                    pending += 1
    # Misses outside the debit range are also charged in the proof.
    direct = Counter()
    for _, _, _, L, _ in births:
        for j in range(k):
            if L < cut(k, j):
                direct[j] += max(0, min(k, L-j+1))
    check(all(misses[j] <= direct[j] for j in misses), "missing windows")
    check(total <= pending+sum(direct.values()), "unaccounted debit")
    return cells, total, pending, backed, direct


def sample(seed, n):
    births, sampled, peak = trace(seed, n)
    gain = len(sampled)
    short = sum(d <= 10 for row in sampled for d in row)
    check(gain >= 2*n and short <= 11*gain*peak, "starting bounds")
    c = [sum(max(L-i+1, 0) for _, _, _, L, _ in births) for i in range(n+1)]
    prefix = [0]
    for v in c:
        prefix.append(prefix[-1]+v)
    y = [f+12*gain*peak for f in prefix]
    marks = paid = full = debts = past = 0
    for k in range(5, n-10):
        horizon, small = 3*k//7, knee(k)
        cells, total, pending, backup, miss = match(births, k)
        check(len(cells) == pending+backup and backup == horizon*c[k], "injection count")
        on_rows = sum(g >= 0 for g, _ in cells)
        check(len(cells)-on_rows <= horizon*n and on_rows <= short+k*n+total, "upper bound")
        for g, a in cells:
            check(0 <= a < n, "bad column")
            if g >= 0:
                check(sampled[g][a] <= 10+7*horizon//3, "long run at a mark")
        for z in range(3*(k-small)):
            j, i = z//7, k-1-z//3
            check(j <= i and cut(k, j) <= i, "grouping")
            check(miss[j]+(i-j)*(c[i]-c[i+1])+c[i] <= c[j], "missing charge")
        check(49*sum(miss.values())+51*prefix[k] <=
              100*prefix[small]+49*horizon*c[k], "aggregate")
        check(51*prefix[k] <= 100*prefix[small]+49*(short+(k+horizon)*n), "matching")
        if k <= peak-10:
            check(51*y[k] <= 100*y[small], "one-scale recurrence")
            check(y[k]**25 <= (37*gain*peak)**25*(k-4)**14, "power bound")
        marks += len(cells)
        paid += pending
        full += backup
        debts += total
        past += on_rows
    check(peak > best(n), "supply")
    return dict(seed=seed, columns=n, gains=gain, peak_active=peak, starts=len(births),
                newborn_windows=sum(c), debits=debts, matched=paid, full=full, marks=marks,
                sampled_marks=past)


def report():
    check(100**25*3**14 < 51**25*10**14, "ratio")
    for j in range(5, 9):
        check((12+5*j)**25 <= 37**25*(j-4)**14, "small scales")
    for s in range(2, 257):
        check(fits(50*s**39, s**25), "power family")
    samples = [sample(x["seed"], x["columns"]) for x in radii.report()["samples"]]
    check(sum(x["matched"] for x in samples) > 0, "no paid cells")
    scales = []
    for p in (6, 8, 9, 10, 11, 12, 15, 20, 30, 40, 60, 100):
        n = 10**p
        scales.append(dict(columns=n, width=2*n+2, horizon=10*n+2,
                           twelve_nineteenths=radii.best(n)-3,
                           exponent_25_39=best(n)-3))
    return dict(samples=samples, scales=scales)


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
