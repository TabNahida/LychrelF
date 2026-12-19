#!/usr/bin/env python3
"""Check coverage by denominators and recover all single-overflow witnesses."""
from collections import Counter
import hashlib
import json
from math import gcd
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.verify_one_overflow_ends import check_shortening
from scripts.verify_odd_short_entries import advance
from scripts.verify_short_periods import examples

CENSUS = ROOT/"results/one_overflow_census.json"
REPORT = ROOT/"results/one_overflow_audit.json"


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def expected():
    # The reduced denominator m must divide 2^p-1, and m^2 divides b-1.
    for p in range(3, 15):
        high = 8192 if p > 11 else 65536
        B = 2**p-1
        for m in range(3, min(256, B)+1, 2):
            if B%m:
                continue
            for n in range(m*m, high, m*m):
                if (n+1).bit_length() < p:
                    continue
                step = n//m
                for a in range(1, m):
                    if gcd(a, m) == 1 and a*step % gcd(B, n) == 0:
                        yield (n+1, p), a*step


def inspect(row):
    p, w = len(row["schedule"]), row["width"]
    b, word = row["base"], row["seed"]
    phases = []
    for _ in range(p):
        phases.append(word)
        word = advance(b, word)
    path = [[z[-i-1] for z in phases]+[z[i] for z in phases] for i in range(w)]
    shortened = check_shortening(b, row["digit"], path)
    check(len(shortened[0]) == 2*w-2, "end length")
    return shortened[0]


def verify(census):
    check((census["through_all_periods"], census["through_period_eleven"]) == (8192, 65536),
          "limits")
    for name in ("one_overflow_forward.cpp", "one_overflow_reverse.cpp"):
        digest = hashlib.sha256((ROOT/"scripts"/name).read_bytes()).hexdigest()
        check(census["hashes"][name] == digest, "source hash")
    cases = {}
    for key, d in expected():
        cases.setdefault(key, []).append(d)
    witnesses, totals, small = [], Counter(), Counter()
    for b, p, v, e, w, f, *ds in census["rows"]:
        digits = sorted(cases.pop((b, p)))
        check(len(ds) == len(digits) and v >= 1 and e >= v-1 and
              w >= len(ds) and f >= w-len(ds), "search statistics")
        check(all(type(a) is int and 0 <= a <= v-1 for a in ds), "distance")
        entry = dict(cases=1, alignments=len(ds), forward_vertices=v, forward_edges=e,
                     reverse_vertices=w, reverse_edges=f)
        totals.update(entry)
        if b <= 8192:
            small.update(entry)
        if not any(ds):
            continue
        distances = {d: a for d, a in zip(digits, ds) if a}
        rows = examples(b, "0"*(p-1)+"1", distances)
        for row in rows:
            trimmed = inspect(row)
            if b == 4501:
                row["phase_one_short"] = trimmed
        witnesses.extend(rows)
    check(not cases, "missing cases")
    check(sorted((s["base"], len(s["schedule"])) for s in witnesses if s["base"] <= 8192)
          == [(3921, 3), (4501, 8), (6022, 6)], "bounded list")
    return dict(totals=totals, through_8192=small, witnesses=witnesses)


if __name__ == "__main__":
    result = verify(json.loads(CENSUS.read_text()))
    REPORT.write_text(json.dumps(result, indent=2)+"\n")
    print(result["totals"], result["through_8192"], len(result["witnesses"]), "proofs")
