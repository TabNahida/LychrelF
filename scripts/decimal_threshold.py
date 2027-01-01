"""A sharp size threshold for a negligible fraction of nonroots.

Lean proves both implications using only natural numbers. This checker
tests the marked classes both by literal additions and by carry paths.
"""
from __future__ import annotations

import argparse
from itertools import product
from math import comb
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_moment as prior, decimal_proportion as share  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_threshold.json"
LEAN = ROOT/"results/decimal_threshold_lean.json"
MODULES = tuple(dict.fromkeys(prior.nine.MODULES[:prior.nine.MODULES.index("PellCount")+1]
                             + share.MODULES)) + prior.MODULES[
    prior.MODULES.index("MomentSum"):prior.MODULES.index("MomentDensity")+1] + tuple("""
    ThresholdRate ThresholdMass ThresholdGroup ThresholdUpper ThresholdPoly ThresholdList
    ThresholdRows ThresholdData ThresholdSplit ThresholdLower ThresholdBinomial ThresholdLimit
""".split())
KEYS = ["DecimalThreshold."+name for name in """
    threshold sufficient necessary fraction polynomial upper lower adequate image_closed
    dominates lower_choose mark single_hit mismatch walk count different apart explicit
    many_splits few_splits total attenuation decay
""".split()]+["DecimalMoment.grouped_positive", "DecimalMoment.one_missing"]


def verify(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, KEYS)
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def word(sums, center):
    return ("".join(str(min(9, q)) for q in sums) + center
            + "".join(str(max(0, q-9)) for q in reversed(sums)))


def sample(qs, odd):
    """Explicit x with x -> y -> target, and an independent path count."""
    check(all(t in (0, 2, 18) for t in qs), "invalid marker")
    x = int(word([9, *(q//2 for q in qs), 0, 10], "5" if odd else ""))
    y = x+int(str(x)[::-1])
    s = str(y)
    r = 6+2*len(qs)+int(odd)
    q = [18, *qs, 1, 1]
    check(len(s) == r and s != s[::-1] and
          [int(s[i])+int(s[-i-1]) for i in range(r//2)] == q and
          (not odd or s[r//2] == "1"), "literal trajectory")
    target = y+int(s[::-1])
    size = 4*3**qs.count(2)
    check(share.fixed(q, "1" if odd else "") == (size, 1, 0, 0, 1),
          "one and only one parent")
    return x, y, target


def check_classes(n, odd):
    groups = [0]*(n+1)
    targets = set()
    for q in product((0, 2, 18), repeat=n):
        x, y, t = sample(q, odd)
        check(t not in targets and len(str(t)) == 7+2*n+odd, "collision or missing growth")
        targets.add(t)
        groups[q.count(2)] += 1
    rows = share.parents.run(sorted(targets))
    check(all(list(map(int, row[4:])) == [1, 0, 0, 1] for row in rows),
          "native counter disagrees")
    counts = [comb(n, k)*2**(n-k) for k in range(n+1)]
    check(groups == counts, "binomial count")
    return [[n, int(odd), k, w, 4*3**k*w, w] for k, w in enumerate(groups)]


def report():
    census = []
    for n in range(7):
        for odd in (False, True):
            census.extend(check_classes(n, odd))
    return dict(fields=["free_pairs", "odd", "marked", "targets", "starts", "reached"],
                examples=[list(sample(t, b)) for t in ((), (0, 2, 18), (2, 2, 2))
                          for b in (False, True)], census=census)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    data = report()
    store(REPORT, data, args.write)
    print("Checked", sum(row[3] for row in data["census"]), "distinct target classes.",
          flush=True)
    if args.lean:
        with TemporaryDirectory() as d:
            verify(args.write, Path(d))


if __name__ == "__main__":
    main()
