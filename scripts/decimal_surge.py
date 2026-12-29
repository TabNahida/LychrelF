"""Check one-step mergers on every decimal orbit with exponent 3/5.

The universal proof is in formal/DecimalSurge.lean. Check the finite
boundary potential, concrete trajectories and integer thresholds here.
"""
from __future__ import annotations

import argparse
from math import isqrt
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_crowds as earlier  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_surge.json"
LEAN = ROOT/"results/decimal_surge_lean.json"
MODULES = (
    "CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "MiddleDigits", "ColumnTape",
    "DecimalStretches", "DecimalIntervals", "DecimalSupply", "DecimalSplits", "RunCertificate",
    "PowerBases", "PowerAncestors", "PowerCount", "EvenEntrance", "PositiveSteps",
    "DecimalRoots", "CrowdCount", "CrowdBlocks", "CrowdAges", "CrowdColumns", "CrowdRows",
    "CrowdMap", "MiddleFlat", "MiddleGrowth", "MiddleDefect", "MiddleBound", "MaximumWord",
    "MaximumFactor", "MaximumTime", "MaximumSplit", "MaximumCross", "GuardColumns", "GuardStep",
    "GuardReference", "GuardTime", "GuardFirst", "MarkerHit", "MarkerBand", "DecimalFront",
    "CrowdFront", "DecimalSweep", "CrowdFace", "CrowdMove", "CrowdShadow", "CrowdSlots",
    "CrowdFees", "CrowdBirths", "CrowdBudget", "CrowdScale", "CrowdCubic", "CrowdHarvest",
    "CrowdGains", "CrowdLedger", "DecimalSurge",
)
KEYS = (
    "DecimalSurge.three_fifths", "DecimalSurge.conditional", "DecimalSurge.roots",
    "DecimalSurge.supply", "DecimalSurge.final_mass", "DecimalSurge.scales",
    "DecimalCrowds.cubic", "DecimalCrowds.balance", "DecimalCrowds.settle",
    "DecimalCrowds.sweep", "DecimalCrowds.first_mass", "DecimalCrowds.starts_total",
    "DecimalCrowds.inventory", "DecimalCrowds.fee", "DecimalCrowds.slots",
    "DecimalCrowds.separate", "DecimalCrowds.survives", "DecimalCrowds.Face.Strip.track",
    "DecimalCrowds.Face.actual", "DecimalCrowds.Cost.certificate",
)


def verify(write):
    from scripts import proof_replay as pr
    with TemporaryDirectory() as tmp:
        data = pr.verify(Path(tmp), MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations")


def fits(n, k):
    """Use the theorem with k+1 active positions, k = u+10."""
    u = k-10
    return 11 <= k <= n and (3*u-1)**2*(168*k)**3 < 4*(9*n-15*u)**3


def best(n):
    """Largest k passing the cubic inequality, or zero."""
    if not fits(n, 11):
        return 0
    lo, hi = 11, n+1
    while lo+1 < hi:
        mid = (lo+hi)//2
        if fits(n, mid):
            lo = mid
        else:
            hi = mid
    check(fits(n, lo) and not fits(n, lo+1), "threshold")
    return lo


def read_table():
    source = (ROOT/"formal/CrowdLedger.lean").read_text()
    data = {int(i): s[::-1] for i, s in re.findall(
        r"^private def row(\d+) : Nat := 0x([0-9a-f]+)$", source, re.M)}
    mapping = {int(i): int(j) for i, j in re.findall(
        r"^    \| (\d+) => row(\d+)$", source, re.M)}
    check(sorted(mapping) == list(range(1, 19)), "missing leading sum")
    return [data[mapping[i]] for i in range(1, 19)]


def move(state, growth, outside):
    """Use integer place values in both orders and keep just five columns."""
    q = [state//361, state//19 % 19, state % 19, 18, 18]
    low = sum(a*10**i for i, a in enumerate(q))+outside
    high = sum(a*10**(4-i) for i, a in enumerate(q))+1

    def at(i):
        return low//10**i % 10+high//10**(4-i+growth) % 10

    loss = int(growth or at(3) != 18)
    check(at(3+loss) == 18, "lost a second column")
    return sum(19**i*at(2+loss-i) for i in range(3)), loss


def potential(rows):
    check(len(rows) == 18 and all(len(x) == 19**3 and set(x) <= set("0123456")
                                  for x in rows), "table format")
    values = [list(map(int, r)) for r in rows]
    edges = equal = 0
    for i in range(19**3):
        next_rows = [[move(i, e, u) for u in range(2)] for e in range(2)]
        for lead in range(1, 19):
            for h in range(2):
                e, first = divmod(lead+h, 10)
                result = lead % 10+(1 if e else first)
                for j, loss in next_rows[e]:
                    left = 3*loss+values[lead-1][i]
                    right = 5*e+values[result-1][j]
                    check(left <= right, "motion bound")
                    edges += 1
                    equal += left == right
    return dict(states=18*19**3, transitions=edges, tight=equal,
                maximum=max(map(max, values)))


def sample(seed, n):
    """Use literal addition to check runs, charges and the cubic estimate."""
    word = seed
    growth = 0
    cold = []
    charges = [dict() for _ in range(n+1)]
    short = [0]*(n+1)
    tips = [0]*(n+1)
    births = [0]*(n+1)
    initial = [0]*(n+1)
    maximum = 0
    check(len(seed) >= 2*n+2 and n >= 11, "sample size")
    d, w = earlier.counts(word, n)
    first = d[:]
    for step in range(10*n):
        current = str(int(word)+int(word[::-1]))
        gain = len(current)-len(word)
        after, whole = earlier.counts(current, n)
        maximum = max(maximum, d.count(0), after.count(0))
        live = 0
        for i in range(n):
            live = live+1 if d[i] == 0 else 0
            for l in range(11, min(after[i], live)):
                births[l] += 1
                initial[l] += after[i] == l+1
                # (source time, width, column) identifies a charge.
                # Windows in one newborn strip may share the same column.
                for h in range(1, (3*(l-10)+6)//7+1):
                    for j in range(i-l+2*h//3+2, i-5*h//3-5+1):
                        if growth >= h:
                            check(cold[growth-h][j] <= l, "unexpected earlier run")
                        owner = charges[l].setdefault((growth-h, j), step)
                        check(owner == step, "reused width and column")
        if gain:
            for l in range(n+1):
                short[l] += sum(v <= l for v in d)
                tips[l] += d.count(l+1)
                check(d.count(l+1) <= after.count(0), "growth boundary")
            cold.append(w)
            growth += 1
        d, w, word = after, whole, current

    mass = [0]*(n+1)
    for l in range(11, n+1):
        u, r = l-10, (3*(l-10)+6)//7
        uncovered = sum(sum(z <= l for z in row) for row in cold)
        check(uncovered+l*tips[l] <= short[l], "row count")
        check(tips[l] <= n+births[l], "window stock")
        check(r*(2*births[l]+u*initial[l]) <= 2*len(charges[l]) <=
              2*(r*n+uncovered), "shadow count")
        if l < n:
            check(tips[l] <= tips[l+1]+first.count(l+1)+initial[l], "run stock")
            check(short[l+1] == short[l]+tips[l], "partition")
            check((20*u+3*u*u)*tips[l] <= 14*short[l]+3*u*u*tips[l+1]+15*u*n, "balance")
        mass[l] = max(0, 7*short[l]-(u-1)*tips[l]-15*u*n)
        if l > 11:
            check(3*(u-1)*mass[l] <= (3*u-1)*mass[l-1], "mass recurrence")
        check(4*mass[l]**3 <= (3*u-1)**2*mass[11]**3, "cubic")
    check(2*n <= growth and maximum > best(n), "sample")
    return dict(seed=seed, columns=n, gains=growth, peak_active=maximum,
                new_windows=sum(births), first_windows=sum(initial),
                charges=sum(map(len, charges)), mass_11=mass[11], mass_n=mass[n])


def example(sums):
    high = [max(a-9, int(i == 0)) for i, a in enumerate(sums)]
    low = [a-b for a, b in zip(sums, high, strict=True)]
    return "".join(map(str, high+low[::-1]))


def report(native=False):
    rows = read_table()
    if native:
        rebuilt = subprocess.check_output([ROOT/"build/native/decimal_surge"], text=True)
        check(rebuilt.splitlines() == rows, "different C++ potential")
    for s in range(2, 101):
        check(fits(25*s**5, max(11, s**3)), "parametric threshold")
    cases = ["1"+"0"*65, "9"*66, example([1]+[9]*32),
             example([10, 1]+[4, 5]*15+[0]), example([18]+[9]*30+[18, 0]),
             example([1]+[4, 4, 14, 14]*8)]
    scales = []
    for k in (6, 9, 10, 11, 12, 15, 20, 30, 40, 60, 100):
        n = 10**k
        scales.append(dict(columns=n, width=2*n+2, horizon=10*n+2,
                           square_bits=isqrt(2*n-1)-3, previous_bits=earlier.guaranteed(n)-3,
                           cubic_bits=best(n)-3))
    return dict(boundary=potential(rows), samples=[sample(x, 32) for x in cases], scales=scales)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    data = report(args.native)
    store(REPORT, data, args.write)
    print("Checked", data["boundary"]["transitions"], "transitions and",
          len(data["samples"]), "rectangles")
    if args.lean:
        verify(args.write)


if __name__ == "__main__":
    main()
