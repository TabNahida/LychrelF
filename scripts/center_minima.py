"""Least return lengths up to seven, and the eight- and ten-step examples."""
from __future__ import annotations

import argparse
from itertools import product
import json
from math import gcd, lcm
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from scripts import center_powers as cp, short_cycles as sc  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/center_minima.json"
BASE = 1446
ALT = "01"*4


def read(name):
    return json.loads((ROOT/"results"/(name+".json")).read_text())


def minima():
    bound = 100001
    three = read("period_three_census")
    six = read("six_returns")
    check(three["max_base"] >= bound and six["through"] >= bound,"coverage")
    hit = {3:{r["base"] for r in three["accepting"] if r["base"] <= bound},
           6:set(six["bases"])}
    for case in read("word_returns")["census"]:
        check(case["through"] >= bound,"missing census")
        hit[case["period"]] = {b for b in case["bases"] if b <= bound}
    check(sorted(hit) == list(range(3,8)), "missing period")
    check(hit[3] <= hit[6], "doubled three-step returns")
    seen = set()
    first = {}
    for p in sorted(hit):
        first[str(p)] = sorted(hit[p]-seen)
        check(hit[p] & seen == (hit[3] if p == 6 else set()),"unexpected overlap")
        seen.update(hit[p])
    check(len(seen) == 182 and sum(b%2 for b in seen) == 29,"union")
    witnesses = {}
    for j in (*cp.JOBS,*sc.JOBS):
        b,p = j[0],len(j[1])
        check(b <= bound and (b in first["6"] if p == 6 else b not in seen), "shorter return")
        witnesses[str(b)] = p
    return dict(through=bound,first=first,additional_examples=dict(sorted(witnesses.items())))


def necklaces():
    for p in (8,9):
        for digits in product("01",repeat=p):
            s = "".join(digits)
            if 1 <= s.count("1") <= p//2 and s != ALT and all(s <= s[i:]+s[:i] for i in range(p)):
                yield s


def close(sums):
    """Evaluate a complete period at once modulo b^4-1."""
    b = BASE
    v = sum(x*b**i for i,x in enumerate(sums))
    c,y = divmod(v,b**4-1)
    check(c in (0,1), "carry bit")
    digits = []
    for _ in range(4):
        y,d = divmod(y,b)
        digits.append(d)
    return c,digits


def four(D,a):
    q = [a,D-a,D-a,a]
    start = q
    row = [D,a]
    for t,g in enumerate(ALT):
        if max(q) == min(q):
            return None
        c,digits = close(q)
        axis = (3+(t+1)//2)%4
        if g == "0":
            h = -int(q[axis]>digits[axis])
        else:
            h = digits[axis]-((digits[axis]-q[axis])%BASE)
        row.extend((h,c))
        q = [d+digits[(axis-j)%4] for j,d in enumerate(digits)]
    return row if q == start else None


def quads():
    n = BASE-1
    step = lcm(n//gcd(n,255),gcd(n,255))
    return [row for D in range(0,4*n+1,step)
            for a in range(max(0,D-2*n),min(D,2*n)+1)
            if (row := four(D,a)) is not None]


def search(folder):
    lines = subprocess.check_output([folder/"center_minima"],text=True).splitlines()
    trees,cycles,inside = {},[],{}
    for line in lines:
        tag,name,*fields = line.split()
        if tag == "T":
            check(name not in trees,"duplicate schedule")
            trees[name] = list(map(int,fields))
        elif tag == "Q":
            cycles.append(list(map(int,[name,*fields])))
        else:
            check(tag == "I" and name not in inside,"protocol")
            inside[name] = list(map(int,fields))
    return dict(trees=trees,cycles=cycles,inverse=inside)


def verify(s):
    check(list(s["trees"]) == list(necklaces()),"binary necklaces")
    check(all(0 <= d < n for n,d in s["trees"].values()),"tree depths")
    check(quads() == s["cycles"],"period-four interiors")
    check({k:v[0] for k,v in s["inverse"].items()} == dict(four=8,flat=86,neutral=256),
          "target counts")
    check(all(0 < k <= n and e > 0 for k,n,e in s["inverse"].values()),"inverse sizes")
    return dict(**minima(), base=BASE, exterior=s)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bin-dir",type=Path,default=ROOT/"build/native")
    ap.add_argument("--search",action="store_true")
    ap.add_argument("--write",action="store_true")
    args = ap.parse_args()
    if args.write and not args.search:
        ap.error("--write needs --search")
    audit = search(args.bin_dir) if args.search else read("center_minima")["exterior"]
    store(REPORT,verify(audit),args.write)
    print("Checked the 182 bases through seven steps and the exclusions in base",BASE)


if __name__ == "__main__":
    main()
