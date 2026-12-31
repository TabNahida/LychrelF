"""Finite root bounds from the exact integer recurrence and a gain budget.

The search over the number of scale changes terminates at its first
fixed point, since the cost of any further iteration increases.
"""
from __future__ import annotations

import argparse
import json
from math import isqrt
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_lifespan as prior, decimal_spatial as spatial  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_envelope.json"
LEAN = ROOT/"results/decimal_envelope_lean.json"
CLOCK = spatial.MODULES[:spatial.MODULES.index("SpatialClock")+1]
MODULES = prior.MODULES + tuple(m for m in CLOCK if m not in prior.MODULES) + (
    "CrowdEnvelope", "DecimalEnvelope", "DecimalWindows",
)
KEYS = tuple("DecimalWindows."+name for name in (
    "families74", "finite", "transfer_through", "move_clear", "by_width", "example196",
    "after_million", "square", "window", "blocks", "conditional", "separate",
)) + tuple("DecimalEnvelope."+name for name in (
    "roots", "conditional", "supply", "clock", "first_gains", "geometric_roots", "geometric_fit",
    "decay", "within", "step", "iterate", "cleared", "naive", "trillion",
)) + ("Spatial.rate", "DecimalLifespan.net", "DecimalCrowds.Cost.certificate")


def verify(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def costs(n, b, k):
    """Yield the two sides of the strict test, in increasing order of depth."""
    check(n >= 0 and b >= 0 and k >= 15, "size or gain budget")
    m = k-10
    reserve = 11*b*k+(m+3*m//7)*n
    lhs, rhs = 2*b*n+n-n*n, 2
    depth = 0
    while True:
        yield depth, m, lhs, rhs*(reserve+m*(4*b+1)*k)
        if m == 5:
            return
        depth += 1
        m = max(5, prior.knee(m))
        lhs *= 51
        rhs *= 100


def witness(n, b, k):
    """Return the first successful depth and its final scale, if any."""
    if k < 15 or k >= n:
        return None
    for d, m, high, low in costs(n, b, k):
        if low < high:
            return d, m
    return None


def best(n, b):
    """Each fixed depth gives a monotone test in K."""
    check(n >= 0 and b >= 0, "size or gain budget")
    if witness(n, b, 15) is None:
        return 0
    l, h = 15, n
    while l+1 < h:
        k = (l+h)//2
        if witness(n, b, k) is None:
            h = k
        else:
            l = k
    check(witness(n, b, l) is not None and witness(n, b, h) is None, "threshold")
    return l


def minimum_budget(n, k):
    """Solve for b directly at each depth, without binary search."""
    check(15 <= k < n, "outside the theorem")
    out = None
    for d, m, _, _ in costs(n, 0, k):
        den = 2*(51**d*n-100**d*(11+4*m)*k)
        if den <= 0:
            continue
        num = 51**d*n*(n-1)+2*100**d*((k-10+3*(k-10)//7)*n+m*k)
        b = num//den+1
        if out is None or b < out:
            out = b
    if out is not None:
        check(witness(n, out, k) is not None and witness(n, out-1, k) is None, "time threshold")
    return out


def interval(length, k):
    """Find a witness within this many consecutive possible merge indices.

    For a fixed depth and K the signed slack is a concave quadratic
    in n once b=floor((length-9)/4)-2n. Check both nearest integers.
    """
    total = (length-9)//4
    if k < 15 or total < 2*(k+1):
        return None
    m = k-10
    margin = m+3*m//7
    d, left, right = 0, 1, 2
    while True:
        rate = (11+4*m)*k
        linear = left*(2*total+1)+right*(2*rate-margin)
        center = linear//(10*left)
        for candidate in (center, center+1):
            n = min(total//2, max(k+1, candidate))
            b = total-2*n
            if left*n*(2*b+1-n) > right*(rate*b+margin*n+m*k):
                check(witness(n, b, k) is not None, "quadratic test")
                return dict(columns=n, gains=b, depth=d, final_scale=m,
                            length=8*n+4*b+9, exponent=k-3)
        if m == 5:
            return None
        d += 1
        left *= 51
        right *= 100
        m = max(5, prior.knee(m))


def by_length(length):
    if interval(length, 15) is None:
        return None
    lo, hi = 15, length
    while lo+1 < hi:
        k = (lo+hi)//2
        if interval(length, k) is None:
            hi = k
        else:
            lo = k
    return interval(length, lo)


def least_length(k):
    check(k >= 15, "require K >= 15")
    lo, hi = 0, 1
    while interval(hi, k) is None:
        lo, hi = hi, hi*2
    while lo+1 < hi:
        l = (lo+hi)//2
        if interval(l, k) is None:
            lo = l
        else:
            hi = l
    return interval(hi, k)


def windows():
    from scripts import decimal_chain
    h = json.loads(decimal_chain.WIDE.read_text())
    through = h["through"]
    check(through == 150_000_000 and h["start"] == 100_000_000, "196 reference")
    examples = []
    for limit in (100_000, 1_000_000, 5_000_000, 10_000_000, 25_000_000, 50_000_000,
                  75_000_000, 100_000_000, through, 500_000_000, 10**9, 10**12):
        proof = by_length(limit)
        length = proof["length"]
        blocks = (through//2+1)//length
        examples.append(dict(limit=limit, square=isqrt((limit-25)//8)-3, **proof,
                             blocks_in_first_half=blocks,
                             guaranteed_steps=through-(blocks*length-1) if blocks else None))
    thresholds = [least_length(q+3) for q in (12, 32, 64, 100, 128, 256, 512, 1000, 1024, 2048,
                                              4096, 10**6)]
    span = (496+3)**2+1
    start, length = 1_000_000, 4*span+13
    check((start-4)//4 >= span+2 and length == 996_021, "square bound")
    guarantee = through-start-74*length+1
    check(guarantee == 75_294_447, "finite transfer")
    short = dict(first=start, groups=74, length=length, exponent=496, guaranteed_steps=guarantee)
    return dict(through=through, examples=examples, thresholds=thresholds, short=short)


def sample(word, n):
    """Count the sampled gains by actual integer addition through 2n gains."""
    b = 2*n
    gains = steps = 0
    check(len(word) >= 2*n+2 and word.isascii() and word.isdigit() and word[0] != "0",
          "decimal source")

    def active(w):
        return sum(0 < int(w[j])+int(w[-1-j]) < 18 for j in range(n))

    peak = active(word)
    while gains < b:
        before = len(word)
        word = str(int(word)+int(word[::-1]))
        steps += 1
        gains += len(word)-before
        peak = max(peak, active(word))
        check(steps <= 4*gains+4, "growth")
    check(steps <= 4*b+1 and peak > best(n, b), "bound")
    return dict(columns=n, gains=b, first_time=steps, peak=peak)


def report():
    samples = []
    for n in (700, 825, 1000):
        for middle in ("0", "9"):
            word = "1"+middle*(2*n)+"1"
            samples.append(dict(middle=middle, **sample(word, n)))
    scales = []
    for p in (4, 5, 6, 8, 9, 10, 11, 12, 15, 20, 30, 40, 60, 100):
        n = 10**p
        row = []
        for b in (n, 2*n, (5*n-2)//2):
            k = best(n, b)
            d, m = witness(n, b, k)
            row.append(dict(gains=b, horizon=4*b+3, exponent=k-3, depth=d, final_scale=m,
                            least_budget=minimum_budget(n, k)))
        scales.append(dict(columns=n, earlier=max(0, prior.best(n)-3), guarantees=row))
    return dict(samples=samples, scales=scales, windows=windows())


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
