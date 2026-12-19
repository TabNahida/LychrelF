#!/usr/bin/env python3
"""Compare the two native inverse engines on every class through base 2^20."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.native import executable  # noqa: E402

REPORT = ROOT/"results/inverse_interval.json"
LIMIT = 2**20
CHUNK = 2048


def check(ok, name):
    if not ok:
        raise ValueError(name)


def clearance(b):
    """Positive-time clearance through A and the exact decrease when also testing time zero."""
    basic = b*(b-1)**2+1
    if b % 2 == 0:
        q = b//(b & -b)
        return basic+(4*b*b-q*q)//3-2*b+q, int(q > 1)
    d = b//2
    clear = basic+b*(b-1)
    even = d % 2 == 0
    if even:
        x = d//2
        clear += x*(3*x+1)**2
        if x % 2 == 0:
            clear += 2*(b-x)*(b+1)
        gap = 5 if x % 2 else 10
    else:
        k = ((b+1) & -(b+1)).bit_length()-1
        t = (b+1) >> k
        if t == 1:
            clear += 3*d+2-int(b == 3)
            gap = k+1-int(k == 2)
        else:
            v = b+2*t-1
            gap = k+4-int(v & (v-1) == 0)
    s = d+1
    while s > 1:
        x = s-1
        clear += x*((d+1)*x+2*d*d+2*d+1)
        clear += (b-x)*(2*b-x+1)
        if x % 2:
            v = b+x
            q = v//(v & -v)
            clear += (v//2-1)*(s//2)+(v*v-q*q)//3-v+q
        if s % 2:
            break
        s //= 2
    return clear, gap


def total_gap(n):
    """Sum of positive minus strict counts over bases 2 through 2^n."""
    check(n >= 3, "the exponent must be at least three")
    return 33*2**(n-3)-4*n-9-sum((n-1)//j for j in range(3, n, 2))


def audit(lo, hi, old, new):
    """Compare row keys including depths and first hits. Reweight by actual digit splits."""
    carry = old.splitlines()
    check(carry[0] == f"B {lo} {hi} 2".encode(), "carry header")
    end = carry[-1].split()
    check(end[0] == b"E" and len(end) == 7, "carry totals")
    pending = {row[2:] for row in carry[1:-1] if row.startswith(b"H ")}
    check(len(pending) == len(carry)-2, "missing or duplicate carry row")
    classes, masses, strict = Counter(), Counter(), Counter()
    data = iter(new.splitlines())
    for b in range(lo, hi+1):
        prefix = str(b).encode()+b" "
        check(next(data, b"") == b"B "+prefix+b"1", "halving header")
        groups = [[0]*5 for _ in range(7)]
        top = 2*b-1
        for line in data:
            if not line.startswith(b"H "):
                break
            row, weight, smallest = line[2:].rsplit(b" ", 2)
            # Equality includes width, exact arrival time, all sums and first positive hit.
            pending.remove(prefix+row)
            w, _, x, y, z, hit = map(int, row.split())
            mass = min(x, top-x)
            if w >= 4:
                mass *= min(y+1, top-y)
            if w == 6:
                mass *= min(z+1, top-z)
            check(mass == int(weight) > 0, "wrong weight")
            n = int(smallest)
            record = groups[w]
            record[0] += 1
            record[1] += mass
            if not record[2] or n < record[2]:
                record[2] = n
            classes[w, hit] += 1
            masses[w, hit] += mass
            if not hit:
                valid = mass-int((x | y | z) % 2 == 0)
                strict[w] += valid
                record[3] += mass
                record[4] += valid
        else:
            raise ValueError("incomplete base")
        for w in range(3, 7):
            check(line == b"W %d %d %d %d %d %d" % (w, *groups[w]), "width totals")
            line = next(data, b"")
        total = [1+sum(group[i] for group in groups) for i in range(5)]
        total[2] = min(group[2] for group in groups if group[2])
        check(line == b"E %d %d %d %d %d" % tuple(total), "base totals")
        if clearance(b) != (total[3], total[3]-total[4]):
            raise ValueError(f"clearance formula in base {b}")
    check(not pending and next(data, None) is None, "missing classes or trailing data")
    for w in range(1, 7):
        check(int(end[w]) == sum(v for (i, _), v in classes.items() if i == w), "carry totals")
    return classes, masses, strict, sha256(old).digest()+sha256(new).digest()


def compare(task):
    lo, hi, carry, halving = task
    old = subprocess.check_output([carry], input=f"{lo} {hi} 2\n".encode())
    new = subprocess.check_output([halving], input="".join(f"{b} 1\n" for b in range(lo, hi+1)).encode())
    return audit(lo, hi, old, new)


def by_width(data):
    return {str(w): {str(hit): n for (i, hit), n in sorted(data.items()) if i == w}
            for w in range(3, 7)}


def run(bin_dir=None, workers=2):
    classes, masses, strict = Counter(), Counter(), Counter()
    digest = sha256()
    with executable("short_ancestors", bin_dir=bin_dir) as carry, \
            executable("five_chains", bin_dir=bin_dir, gmp=True) as halving:
        jobs = [(lo, min(LIMIT, lo+CHUNK-1), carry, halving) for lo in range(2, LIMIT+1, CHUNK)]
        with ProcessPoolExecutor(max_workers=workers) as pool:
            for c, m, s, hashes in pool.map(compare, jobs):
                classes.update(c)
                masses.update(m)
                strict.update(s)
                digest.update(hashes)
    census = json.loads((ROOT/"results/entrance_times.json").read_bytes())["census"]
    check(census["through"] == LIMIT and census["first_by_width"] == by_width(classes), "first times")
    count = LIMIT-1
    gap = sum(masses[w, 0]-strict[w] for w in range(3, 7))
    check(gap == total_gap(LIMIT.bit_length()-1), "sum of convention changes")
    files = [Path(__file__).resolve(), ROOT/"scripts/five_chains.cpp", ROOT/"scripts/short_ancestors.cpp",
             ROOT/"scripts/native.py"]
    return dict(first=2, last=LIMIT, chunk=CHUNK, batches=len(jobs), ordered_chunk_sha256=digest.hexdigest(),
                positive_minus_strict=gap,
                classes=sum(classes.values()), by_first_classes=by_width(classes),
                by_first_integers=by_width(masses), strict_integers=dict(sorted(strict.items())),
                including_targets=dict(members=count+sum(masses.values()), clear_strict=count+sum(strict.values()),
                                       clear_positive=count+sum(masses[w, 0] for w in range(3, 7))),
                sources={f.name: sha256(f.read_bytes()).hexdigest() for f in files},
                scope="Every (base, class) checked for depth and first hit. Only including_targets "
                      "adds the target for each base. Zero in a first-hit table means clear through A.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--workers", type=int, default=2)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("at least one worker is required")
    data = run(args.bin_dir, args.workers)
    raw = json.dumps(data, indent=2, sort_keys=True)+"\n"
    if args.write:
        REPORT.write_text(raw)
    check(REPORT.read_text() == raw, "inverse interval differs")
    print("Compared", data["classes"], "classes through base", LIMIT, "including depths and first times")


if __name__ == "__main__":
    main()
