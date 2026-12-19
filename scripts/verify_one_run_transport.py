#!/usr/bin/env python3
"""Check the weighted two-congruence calculation on literal reverse-and-add columns."""
from collections import Counter
from math import gcd
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.one_run_catalog import catalogue

REPORT = ROOT/"results/one_run_transport.json"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def transport(family):
    n, b = family.base-1, family.base
    p = len(family.schedule)
    schedule = tuple(map(int, family.schedule))
    g, B, L = sum(schedule), (1 << p)-1, 1 << (p-1)
    M = gcd(n, B)
    N = gcd(n, B*M)
    weights = [L >> i for i in range(p)]
    words = list(family.phases(2))
    carries = []
    for word, overflow in zip(words, schedule, strict=True):
        row = [0]
        for x, y in zip(word, word[::-1]):
            row.append((x+y+row[-1])//b)
        require(row[-1] == overflow, "schedule")
        carries.append(row)
    old = [0]*p
    S = X = total = 0
    defects = []
    for j in range(family.width):
        sums = [w[j]+w[-1-j] for w in words]
        s = x = r = e = prefix = 0
        for i, (w, bit, cs) in enumerate(zip(weights, schedule, carries)):
            low, high, inner = cs[j+1], cs[-j-1], cs[-j-2]
            v = sums[i]-b*high+low if bit else low-inner
            require(sums[(i+1)%p] == 2*sums[i]+old[i]-v-n*(low+high), "column")
            old[i] = v
            if low != high:
                require(sums[i] == n, "nonneutral defect")
                defects.append([j, i, high-low])
            s += w*v
            x += w*(prefix if bit else inner)
            r += w*(low+high)
            e += w*(high-low)
            prefix = 2*prefix+v
        require(s == prefix and s-S == B*sums[0]-n*r, "first identity")
        require(s%M == 0 and (s-g*L*sums[0]+x-X+e)%M == 0, "prefix identity")
        total += e
        S, X = s, x
        require((g*L*S-B*X-B*total)%N == 0, "second congruence")
    d = family.digit
    expected = []
    for bit in schedule:
        d = 2*d % n
        expected.append(d if bit else 0)
    require(expected == old and d == family.digit and g*d%M == 0, "stable cut")
    return dict(base=b, width=family.width, period=p, growth=g, first_modulus=M,
                second_modulus=N, S=S, X=X, correction=total,
                residue=(g*L*S-B*X)%N, defects=defects)


def verify():
    rows = [transport(f) for f in catalogue().values()]
    reference = next(r for r in rows if r["base"] == 44426)
    require(reference["defects"] == [[6208, 2, 1], [6208, 3, -1]] and
            reference["residue"] == 15 and reference["correction"] == 1, "critical example")
    return dict(bases=len(rows), layers=sum(r["width"] for r in rows),
                columns=sum(r["width"]*r["period"] for r in rows),
                by_period=Counter(r["period"] for r in rows),
                nonzero_residues=[r["base"] for r in rows if r["residue"]], rows=rows)


if __name__ == "__main__":
    data = verify()
    REPORT.write_text(json.dumps(data, indent=2)+"\n")
    print({k:v for k,v in data.items() if k!="rows"})
    print([(r["base"], len(r["defects"]), r["correction"]) for r in data["rows"] if r["defects"]])
