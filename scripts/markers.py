"""Exact marker counts, direct arithmetic samples and optional native/Lean checks."""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
from random import Random
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import guard, proof_replay, verify_catalogue_export as replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

MODULES = (*guard.MODULES[:guard.MODULES.index("GuardWords")], "MarkerHit", "MarkerBand",
           "MarkerBudget", "MarkerRun", "MarkerBinary", "MarkerStrip", "MarkerCount",
           "MarkerBound", "MarkerPattern", "Markers")
KEYS = ["Marker."+s for s in (
    "sound", "separated", "parameters", "sliding", "tall", "max_excludes", "Band.last",
    "basic", "accelerated", "decimal", "Binary.charge", "Binary.through",
    "Count.recurrence", "Count.sliding", "Pattern.binary_sound", "Pattern.run_sound")]
CASES = ((2, 14, 1), (2, 17, 1), (2, 20, 1), (2, 20, 2), (2, 23, 2),
         (3, 12, 1), (3, 13, 1), (3, 14, 1), (3, 14, 2), (3, 15, 2), (4, 12, 1))


def span(b: int, t: int) -> int:
    check(b >= 2 and t >= 0, "base or time")
    if b == 2:
        return 3*t+4
    r = (b-1).bit_length()
    return t+5 if r == 2 else (6*r+(r+2)*t-8)//(2*r)+4


def block(b: int, t: int):
    """Return length, counts for unrestricted and initial positions."""
    w = span(b, t)
    if b == 2:
        return w, 2**(t+2), 2**(t+1)
    h = b*(b-1)//2
    # Removing all-even patterns only matters in odd bases.
    bad = (b//2)**6 if b % 2 else 0
    count = (h**3-bad)*b**(w-3)
    return w, count, count


def no_witness(b, d, t):
    """Exact number of d-digit integers with no occurrence of this marker."""
    check(d > 0, "width")
    m, single = divmod(d, 2)
    if not m:
        return b-1
    w, count, first = block(b, t)
    total = [1]
    for i in range(1, m):
        total.append(b*b*total[-1] - (count*total[i-w] if i >= w else 0))
    return (b*(b-1)*total[-1] - (first*total[m-w] if m >= w else 0))*b**single


def automaton(b, d, t):
    """Independently count by following the longest live prefix.

    Read actual ordered digit pairs. Partial markers start at the high sum
    in bases >= 3, or at an initial 1 followed by 0 in binary. Internal
    ones in binary are always followed by 2.
    """
    from collections import Counter
    w = span(b, t)
    live = {(0, False): 1}
    for i in range(d//2):
        weights = Counter(x+y for x in range(int(i == 0), b) for y in range(b))
        dest = Counter()
        for (j, odd), count in live.items():
            for q, weight in weights.items():
                if b == 2:
                    # Track the exact prefix string, including possible 1 suffixes.
                    p = "1"+"012"*(t+1)
                    s = p[:j]+str(q)
                    while not p.startswith(s):
                        s = s[1:]
                    if len(s) < w:
                        dest[len(s), False] += count*weight
                    continue
                if q >= b:
                    dest[1, bool(q % 2)] += count*weight
                elif j and ((q == b-1) == (2 <= j < w-1)):
                    flag = odd or q % 2 != 0
                    if j+1 < w:
                        dest[j+1, flag] += count*weight
                    elif not flag:
                        dest[0, False] += count*weight
                else:
                    dest[0, False] += count*weight
        live = dest
    return sum(live.values()) * (b if d % 2 else 1) if d > 1 else b-1


def planted(b, t, index, rng):
    w = span(b, t)
    sums = ([1]+[0, 1, 2]*(t+1) if b == 2 else
            [2*b-3, rng.randrange(b-1)]+[b-1]*(w-3)+[rng.randrange(b-1)])
    m = index+w+rng.randrange(8)
    a = [rng.randrange(b) for _ in range(2*m+rng.randrange(2))]
    a[0] = rng.randrange(1, b)
    for j, q in enumerate(sums, index):
        x = rng.randrange(max(int(not j), q-b+1), min(b-1, q)+1)
        a[j], a[-1-j] = x, q-x
    n = 0
    for x in a:
        n = n*b+x
    check(not guard.visits(b, n, t), "planted marker hit")


def report():
    rng = Random(196)
    checks = samples = 0
    for b in (2, 3, 4, 5, 6, 7, 9, 10, 13, 16, 17, 31, 32, 33):
        for t in (0, 1, 2, 4, 11):
            w, count, _ = block(b, t)
            for d in (1, 2*w-1, 2*w, 2*w+3, 4*w+2, 6*w+5):
                misses = no_witness(b, d, t)
                check(misses == automaton(b, d, t), "prefix count")
                p = Fraction(count, (b*b)**w)
                check(Fraction(misses, (b-1)*b**(d-1)) <=
                      (1-p)**max(0, d//2-w+1), "sliding bound")
                checks += 1
        for t in (1, 2, 3, 5, 9, 16, 28, 50):
            for i in range(6):
                planted(b, t, i, rng)
                samples += 1
    return dict(sources={name: replay.digest(ROOT/"formal"/(name+".lean")) for name in MODULES},
                automaton_checks=checks, planted=samples,
                witnesses=[dict(base=b, digits=d, steps=t, total=(b-1)*b**(d-1),
                                with_marker=(b-1)*b**(d-1)-no_witness(b, d, t))
                           for b, d, t in CASES])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--keep", type=Path)
    parser.add_argument("--native", type=Path, help="exhaustive marker_scan binary")
    args = parser.parse_args()
    if args.keep and not args.lean:
        parser.error("--keep requires --lean")
    data = report()
    print("Checked", data["automaton_checks"], "counts and", data["planted"], "starts", flush=True)
    if args.native:
        for row in data["witnesses"]:
            params = [row["base"], row["digits"], row["steps"]]
            msg = subprocess.check_output([args.native, *map(str, params)], text=True)
            check(json.loads(msg) == row, "native digit scan")
        print("Exhausted", sum(x["total"] for x in data["witnesses"]), "input cases", flush=True)
    store(ROOT/"results/markers.json", data, args.write)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(args.keep or Path(tmp), MODULES, KEYS)
        store(ROOT/"results/markers_lean.json", proof, args.write)
        print("Checked", proof["declarations_checked"], "declarations with both kernels")


if __name__ == "__main__":
    main()
