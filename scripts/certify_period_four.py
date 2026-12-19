#!/usr/bin/env python3
"""Check both possible growth rates at period four through base 100001."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.verify_short_periods import check_seed, examples

SOURCES = [ROOT/"scripts"/f"{s}.cpp" for s in ("one_overflow_forward", "one_overflow_reverse",
           "period_four_pairs", "audit_period_four_pairs")]
REPORT = ROOT/"results/period_four_census.json"
LIMIT = 100001


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digits(n, g):
    for m in (3, 5, 15):
        if n%(m*m) or (g==2 and m==3):
            continue
        for j in range(1, m):
            if gcd(m, j)==1 and (g==1 or j < (4*j)%m):
                yield j*(n//m)


def single():
    for n in range(9, LIMIT):
        ds = sorted(digits(n, 1))
        if ds:
            yield n+1, ds


def paired(part):
    for k in range(1+part, (LIMIT-1)//25+1, 4):
        for d in digits(25*k, 2):
            yield 25*k+1, d


def analyze_single(first, second):
    counts = Counter()
    records, witnesses = [], []
    for (b, ds), a, z in zip(single(), first.splitlines(), second.splitlines(), strict=True):
        low, high = a.split(), z.split()
        require(low[:2] == high[:2] == [str(b), "0001"] and low[4:] == high[4:], "single case")
        lengths = list(map(int, low[4:]))
        require(len(lengths)==len(ds) and min(lengths)>=0, "single distances")
        fv, fe, rv, re = map(int, low[2:4]+high[2:4])
        counts.update(cases=1, alignments=len(ds), inward=fv, outward=rv)
        records.append([b, fv, fe, rv, re, *lengths])
        if any(lengths):
            found = {d: w for d, w in zip(ds, lengths) if w}
            witnesses.extend(examples(b, "0001", found))
    return counts, records, witnesses


def analyze_pairs(pairs):
    records, witnesses = [], []
    counts = Counter()
    for part, (producer, audit) in zip(range(4), pairs, strict=True):
        for (b,d), a,z in zip(paired(part), producer.splitlines(), audit.splitlines(), strict=True):
            base, digit, w, v, *word = map(int, a.split())
            x,y,j,u = map(int, z.split())
            require((x,y)==(base,digit)==(b,d) and w==j and 2*w==len(word), "paired case")
            require(v>0 and u>0, "empty search")
            records.append([b,d,w,v,u])
            counts.update(alignments=1, products=v, individual=u)
            if w:
                mismatches = check_seed(b, (0,1,0,1), d, word)
                witnesses.append(dict(base=b, schedule="0101", digit=d, width=w,
                                      mismatch_depths=mismatches, seed=word))
    counts["cases"] = len({v[0] for v in records})
    return counts, sorted(records), witnesses


def compare(first, pairs):
    a, x, seeds = analyze_single(*first)
    b, y, additional = analyze_pairs(pairs)
    seeds.extend(additional)
    seeds.sort(key=lambda s: (s["base"], s["schedule"], s["digit"]))
    require((a["cases"], b["cases"], b["alignments"]) == (14667, 4000, 9776), "coverage")
    return dict(limit=LIMIT, sources={p.name: sha256(p.read_bytes()).hexdigest() for p in SOURCES},
                one=a, two=b, single=x, paired=y, witnesses=seeds)


def run(threads):
    with tempfile.TemporaryDirectory() as tmp:
        exe = [Path(tmp)/s.stem for s in SOURCES]
        for s, f in zip(SOURCES, exe):
            subprocess.run(["g++", "-std=c++20", "-O3", "-march=native", "-Wall", "-Wextra",
                            s, "-o", f], check=True)

        def call(program, text):
            return subprocess.check_output([program], input=text, text=True)

        single_data = "".join(f"{b} 0001 {len(ds)} "+" ".join(map(str, ds))+"\n"
                              for b, ds in single())
        first = [call(f, single_data) for f in exe[:2]]

        def groups(part):
            queries = "".join(f"{b} {d}\n" for b, d in paired(part))
            return [call(f, queries) for f in exe[2:]]

        with ThreadPoolExecutor(max_workers=threads) as pool:
            return compare(first, pool.map(groups, range(4)))


def save(data):
    REPORT.write_text(json.dumps(data, separators=(",", ":"))+"\n")
    print(data["one"], data["two"], len(data["witnesses"]), "proofs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--threads", type=int, default=4)
    args = parser.parse_args()
    save(run(args.threads))
