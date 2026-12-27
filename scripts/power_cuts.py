"""Power-of-two bases, moving cuts and exact meeting times.

The native census starts from all compositions into an even number of
chunks of length >=3. Python independently enumerates admissible strips,
checks actual reverse-and-add paths and counts classes and seeds by width.
"""
from __future__ import annotations

import argparse
from collections import Counter
from math import comb
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay  # noqa: E402
from scripts.return_seeds import check, step, store  # noqa: E402

REPORT = ROOT / "results/power_cuts.json"
LEAN = ROOT / "results/power_cuts_lean.json"
MODULES = (*proof_replay.replay.MODULES, "PowerBases", "RadixShift", "CutShape",
           "CutDigits", "CutMirror", "CutCarry", "CutFamily", "CutLabels",
           "CutDecode", "CutMeeting", "CutClasses", "CutCount", "CutImages")
KEYS = ["PowerCuts.Strip."+k for k in ("strict", "progress", "allSteps", "exactTime", "meet",
                                      "necessity", "realize", "recurrence", "classes",
                                      "atTwoHundred", "atOneThousand", "imageIndex", "deadline", "sharp")]

LIMIT = 45
EXPONENTS = (1, 2, 3, 4)


def coefficients(top, numerator, denominator):
    """Power series with constant denominator term 1 (omitted)."""
    values = []
    for d in range(top+1):
        value = numerator[d]
        for shift, c in denominator.items():
            if d >= shift:
                value -= c*values[d-shift]
        values.append(value)
    return values


def images(top, rounds):
    """Output counts for all widths after 'rounds' complete rounds."""
    check(rounds >= 0, "negative time")
    n = rounds
    num = Counter({7: 1, 8: 1, 9: -1, 10: -1, 14: 1, 16: -1})
    num.update([n+9, n+10, n+15, n+16])
    den = Counter({2: -2, 4: 1, 8: -2, 10: 2, 14: -1, 16: 1})
    den.subtract([2*n+10, 2*n+16])
    return coefficients(top, num, den)


def classes(top):
    """Include the zero-part label when the exterior has room."""
    counts = coefficients(top, Counter({7: 1}), {1: -1, 7: -1})
    for d in range(7, top+1):
        check(counts[d] == sum(comb(d-7-6*j, j) for j in range((d-7)//7+1)),
              "stars and bars")
    return counts


def expected(top):
    check(top >= 8, "top width")
    counts = classes(top)
    local = coefficients(top, Counter({7: 1, 8: 1}), {2: -2, 4: 1, 6: -1})
    rows = []
    data = [images(top, n) for n in range(top-7)]
    for d in range(6, top+1):
        total = sum(comb(d-2*m-1, m-1) for m in range(2, d//3+1, 2))
        sizes = [a[d] for a in data[:max(0, d-8)+1]]
        check(sizes[-1] == counts[d] and sizes == sorted(sizes, reverse=True), "stability")
        if d >= 9:
            check(sizes[-2] == counts[d]+1, "last merge")
        rows.append([d, total, local[d], *sizes])
    return rows


def labels(budget):
    yield ()
    for w in range(7, budget+1):
        for tail in labels(budget-w):
            yield (w,)+tail


def generate(pairs, prev=1):
    """All choices of heights and gaps from the outside to the center."""
    w, *rest = pairs
    for h in range((w-6-prev) % 2, w-5-prev, 2):
        g = (w-6-prev-h)//2
        left, right = 3+g+h, 3+g+prev
        if not rest:
            yield (left, right)
        else:
            for inner in generate(rest, h):
                yield (left, *inner, right)


def orbit_label(a):
    return tuple(x+y for x, y in zip(a[1:len(a)//2], a[-2::-1]))


def heights(a):
    result = []
    p = 1
    for x, y in zip(a[:len(a)//2], reversed(a)):
        p += x-y
        check(p >= 0 and x >= p+3 and x+y >= 7, "inadmissible")
        result.append(p)
    return tuple(result)


def advance(a):
    """Update in original coordinates by taking the later cut."""
    left = right = prev = 0
    out = []
    for x, y in zip(a, reversed(a)):
        left += x
        right += y
        z = max(left, right)
        out.append(z-prev)
        prev = z
    out[-1] += 1
    return tuple(out)


def meeting(a, c):
    """First common seed width, or None for disjoint paths."""
    if orbit_label(a) != orbit_label(c):
        return None
    d, e = sum(a), sum(c)
    width = max(d, e)
    for h, j in zip(heights(a), heights(c), strict=True):
        if d+h != e+j:
            width = max(width, d+h-1, e+j-1)
    return width


def encode(b, a):
    return tuple(d for i, w in enumerate(a)
                 for d in ((b-2, b-1)+(0,)*(w-2) if i%2 else (1, 0)+(b-1,)*(w-2)))


def check_trajectories():
    """Recover the first intersection at arbitrary offsets by actual additions."""
    top = 21
    seeds = []
    for d in range(7, top+1):
        for label in labels(d-7):
            for a in generate((d-sum(label), *label)):
                check(orbit_label(a) == label and sum(a) == d, "class construction")
                seeds.append(a)
    check(len(set(seeds)) == len(seeds) == sum(images(top, 0)), "seed count")
    for r in EXPONENTS:
        b = 2**r
        histories = []
        for a in seeds:
            x = encode(b, a)
            record = {}
            u = a
            for d in range(sum(a), 2*top+1):
                check(x == encode(b, u) and orbit_label(u) == orbit_label(a) and len(x) == d, "round")
                for j in range(r+1):
                    check(x != x[::-1] and len(x) == d, "palindrome or width")
                    record[x] = (d, j)
                    x = step(b, x)
                u = advance(u)
            for c, earlier in histories:
                first = meeting(a, c)
                hits = record.keys() & earlier.keys()
                if first is None:
                    check(not hits, "unexpected intersection")
                else:
                    check(first <= 2*top and hits and min(record[x] for x in hits) == (first, 0)
                          and all(earlier[x] == record[x] for x in hits), "first intersection")
            histories.append((a, record))
    return dict(width=top, seeds=len(seeds), pairs=comb(len(seeds), 2), checked_to_width=2*top)


def verify(native=None):
    rows = expected(LIMIT)
    if native:
        for r in EXPONENTS:
            raw = subprocess.check_output([native, str(r), str(LIMIT)], text=True)
            check([list(map(int, l.split())) for l in raw.splitlines()] == rows,
                  f"mismatch in base {2**r}")
    top = 1000
    final = classes(top)
    counts = {n: images(top, n) for n in (0, 1, 2, 5, 10, 20, 50, 100)}
    check(images(top, top-8) == final, "full stabilization")
    check(images(top, top-9)[top] == final[top]+1, "sharp time")
    samples = [
        dict(width=d, classes=final[d], after_rounds={str(i): v[d] for i, v in counts.items()})
        for d in (45, 64, 100, 200, 1000)
    ]
    return dict(samples=samples, cross_width=check_trajectories(),
                census=dict(bases=[2**r for r in EXPONENTS], through=LIMIT,
                            columns=["width", "all_vectors", "one_round_matches",
                                     "distinct_values_after_0_to_max_0_D_minus_8_rounds"],
                            per_base=rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, help="path to the power_cuts executable")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    if args.write and not args.native:
        parser.error("--write requires the independent C++ enumeration via --native")
    report = verify(args.native)
    store(REPORT, report, args.write)
    print("Checked cut dynamics and first meetings. Classes at 200 digits:",
          report["samples"][3]["classes"])
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN, proof_replay.verify(Path(tmp), MODULES, KEYS), args.write)
        print("Both kernels verified the orbit, class count and sharp delay theorems")


if __name__ == "__main__":
    main()
