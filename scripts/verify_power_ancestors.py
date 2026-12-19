#!/usr/bin/env python3
"""Schedule C++ inverse scans and check the full A_1 classification with independent integers."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.native import executable  # noqa: E402

REPORT = ROOT/"results/power_ancestors.json"
BASES = (*range(2, 65, 2), 80, 96, 100, 126, 128, 192, 256)


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def number(b, ds):
    value = 0
    for d in ds:
        check(0 <= d < b, "invalid digit")
        value = value*b+d
    return value


def digits(b, n):
    ds = []
    while n:
        n, d = divmod(n, b)
        ds.append(d)
    return ds[::-1]


def goal(b):
    return number(b, [1, 0, b-1, b-2, b-1, 0, 0])


def classes(b):
    """Map (length, S0, S1, S2) to arrival time, doubling an unpaired middle digit."""
    check(b >= 2 and b % 2 == 0, "base must be even")
    result = {(6, b, b-1, b-2): 1}
    t, depth = b, 2
    while t >= 2:
        result[5, t-1, 2*b-t-1, 2*b-2] = depth
        if t % 2:
            break
        t, depth = t//2, depth+1
    return result


def splits(b, key):
    width, *sums = key
    check(width in (5, 6), "unsupported successful width")
    choices = []
    for i, s in enumerate(sums):
        choices.append([(u, s-u) for u in range(int(i == 0), b)
                        if 0 <= s-u < b and (i != width-1-i or 2*u == s)])
    check(all(choices), "empty pair range")
    return choices


def combine(b, width, pairs):
    left, right = zip(*pairs)
    return number(b, left+right[:width//2][::-1])


def direct(b):
    """Plain descending integer DP with no width, time or pattern cutoff."""
    dest = goal(b)
    hit = {dest: 0}
    for n in range(dest-1, 0, -1):
        x, reverse = n, 0
        while x:
            x, d = divmod(x, b)
            reverse = reverse*b+d
        if n+reverse in hit:
            hit[n] = hit[n+reverse]+1
    return hit


def trajectory(b, x, depth):
    m = b.bit_length()-1
    power = b == 2**m
    for i in range(depth+(4*(2*m+2) if power else 0)+1):
        ds = digits(b, x)
        check(ds != ds[::-1] or (not power and i == 0), "unexpected palindrome on prefix")
        if i == depth:
            check(x == goal(b), "wrong first visit")
        if power and i >= depth:
            check(len(ds) == 7+(i-depth)//(m+1), "predicted exact width")
        x += number(b, ds[::-1])


def verify(b, text):
    data = iter(text.splitlines())
    check(next(data, "") == f"B {b} {goal(b)}", "base or entrance")
    scanned, hits = {}, {}
    for row in data:
        tag, *args = row.split()
        if tag == "H":
            w, s0, s1, s2, d, mass, least = map(int, args)
            key = w, s0, s1, s2
            check(key not in hits, "duplicate class")
            hits[key] = d, mass, least
        else:
            check(tag == "W", "unknown row")
            w, patterns, total, steps = map(int, args)
            check(1 <= w <= 6 and w not in scanned, "invalid width")
            count = b-1 if w == 1 else (2*b-2)*(2*b-1)**(w//2-1)*b**(w % 2)
            check(patterns == count and total == (b-1)*b**(w-1) and steps >= count,
                  "incomplete width scan")
            scanned[w] = patterns, total, steps
    check(sorted(scanned) == list(range(1, 7)), "missing widths")
    expected = classes(b)
    check({k: row[0] for k, row in hits.items()} == expected, "arrival classes differ")
    by_depth = Counter({0: 1})
    materialized = {goal(b): 0}
    literal = b <= 10
    q = b//(b & -b)
    m = (b & -b).bit_length()-1
    mirrors = []
    for key, (depth, mass, least) in hits.items():
        choices = splits(b, key)
        check(mass == prod(map(len, choices)), "mass")
        check(least == combine(b, key[0], [c[0] for c in choices]), "least split")
        if all(s % 2 == 0 for s in key[1:]):
            pairs = [(s//2, s//2) for s in key[1:]]
            mirror = combine(b, key[0], pairs)
            mirrors.append(mirror)
            trajectory(b, mirror, depth)
        trajectory(b, least, depth)
        by_depth[depth] += mass
        if literal:
            for pairs in product(*choices):
                n = combine(b, key[0], pairs)
                check(n not in materialized, "overlapping classes")
                materialized[n] = depth
    if literal:
        check(direct(b) == materialized, "literal ancestor set")
    u, v = q//2, b-1-q//2
    check(mirrors == ([] if q == 1 else [number(b, [u, v, b-1, v, u])]), "initial palindrome")
    check(3*sum(by_depth.values())+2*b*b+3*b+q*q == 3*b**3+3+3*q, "cubic total")
    check(max(by_depth) == m+1+int(q > 1), "maximum depth")
    first = min(x[2] for x in hits.values())
    check(first == b**4+b**3-2, "minimum")
    return dict(base=b, goal=goal(b), least=first, inputs=sum(by_depth.values()), odd_part=q,
                initial_palindromes=mirrors,
                by_depth=[by_depth[d] for d in range(max(by_depth)+1)],
                positive_starts_represented=sum(x[1] for x in scanned.values()),
                vectors_scanned=sum(x[0] for x in scanned.values()), literal_through=goal(b) if literal else 0,
                native_sha256=sha256(text.encode()).hexdigest())


def run(bin_dir=None):
    rows = []
    with executable("power_ancestors", bin_dir=bin_dir) as exe:
        for b in BASES:
            text = subprocess.check_output([exe], input=f"{b}\n", text=True)
            rows.append(verify(b, text))
    sources = [Path(__file__).resolve(), ROOT/"scripts/power_ancestors.cpp", ROOT/"scripts/native.py"]
    return dict(rows=rows, sources={f.name: sha256(f.read_bytes()).hexdigest() for f in sources},
                vectors_scanned=sum(x["vectors_scanned"] for x in rows),
                represented=sum(x["positive_starts_represented"] for x in rows),
                scope="Exact ancestors of A_1 including A_1. Finite controls for the Lean theorems.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--bin-dir", type=Path)
    args = parser.parse_args()
    result = run(args.bin_dir)
    text = json.dumps(result, sort_keys=True, indent=2)+"\n"
    if args.write:
        REPORT.write_text(text)
    check(text == REPORT.read_text(), "inverse scan replay")
    print("Verified", result["vectors_scanned"], "sum vectors representing",
          result["represented"], "positive inputs")


if __name__ == "__main__":
    main()
