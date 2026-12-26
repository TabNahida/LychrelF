"""Exhaust prescribed periods, with a separate all-base period-nine sweep at growth one."""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, product
import json
from math import gcd, lcm, prod
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.return_seeds import certify, check, command, store  # noqa: E402

REPORT = ROOT / "results/return_minima.json"
WIDE = "000000001"
BOUND = 134216195
BUDGET = 200000
MODES = ("interval", "packed")
EXPECTED = {
    (426, "01010101"): 805,
    (802, "00010001"): 116,
    (2313, "00010001"): 291,
    (3921, "001001001"): 16,
    (13, "0000101001"): 55,
    (15718074, WIDE): 12015,
    (134216195, WIDE): 119,
}


def schedules(p):
    # All rotations are tested for canonicality. Each nonconstant string's
    # least rotation ends at an overflow. Shorter repeating words are allowed.
    for bits in product("01", repeat=p):
        g = bits.count("1")
        if not 1 <= g <= 2*p//3:
            continue
        if bits == min(bits[i:]+bits[:i] for i in range(p)):
            yield "".join(bits)


def plan():
    # Every line is (schedule, first base, inclusive end, stride, omit if
    # this divisor divides b-1, maximum number of records).
    for p in (8, 9, 10):
        for w in schedules(p):
            g = w.count("1")
            if w == WIDE:
                yield w, 50, BOUND, 49, 0, BUDGET
                yield w, 5330, BOUND, 5329, 49, BUDGET
            elif 2*g > p:
                yield w, 4, 4, 1, 0, BUDGET
            elif p == 8 and g == 4:
                yield w, 4, 426, 2, 0, BUDGET
                yield w, 5, 2313, 2, 0, BUDGET
            else:
                yield w, 4, {8: 2313, 9: 3921, 10: 13}[p], 1, 0, BUDGET


def eligible(b, w):
    n, g = b-1, w.count("1")
    M = gcd(n, 2**len(w)-1)
    return [j*n//M for j in range(1, M) if (j*n//M)*g % M == 0]


def single_coverage(p, lo, hi, stride, skip):
    """Count eligible bases and reduced fractions without visiting each base.

    For a prime power r^e exactly dividing 2^p-1, a denominator containing
    r^j, j>0, requires r^(e+j) | (b-1). This also handles repeated primes.
    """
    check((lo-1) % stride == 0, "stride origin")
    n = (1 << p)-1
    factors = []
    r = 2
    while n > 1:
        if n % r == 0:
            e = 0
            while n % r == 0:
                n //= r
                e += 1
            factors.append((r, e))
        r += 1

    def count(divisor):
        d = lcm(divisor, stride)
        total = (hi-1)//d-(lo-2)//d
        if skip:
            a = lcm(d, skip)
            total -= (hi-1)//a-(lo-2)//a
        return total

    cases = targets = 0
    for size in range(1, len(factors)+1):
        for subset in combinations(factors, size):
            multiples = prod(r**(e+1) for r, e in subset)
            cases += (-1)**(size+1)*count(multiples)
            for powers in product(*(range(1, e+1) for _, e in subset)):
                extra = prod(r**(j-1) for (r, _), j in zip(subset, powers))
                phi = extra*prod(r-1 for r, _ in subset)
                targets += phi*count(multiples*extra)
    return cases, targets


def coverage(spec):
    w, lo, hi, stride, skip, _ = spec
    # Any growth coprime to 2^p-1 has the same middle filter as growth one.
    if gcd(w.count("1"), (1 << len(w))-1) == 1 and lo != hi and (lo-1) % stride == 0:
        return single_coverage(len(w), lo, hi, stride, skip)
    count = pairs = 0
    for b in range(lo, hi+1, stride):
        if skip and not (b-1) % skip:
            continue
        ds = eligible(b, w)
        count += bool(ds)
        pairs += len(ds)
    return count, pairs


def validate(spec, rec):
    w, lo, hi, stride, skip, _ = spec
    check(tuple(rec["range"]) == spec, "wrong batch")
    check(coverage(spec) == (rec["cases"], rec["targets"]), "coverage")
    check(all(rec[k] >= 0 for k in ("inward", "outward", "closed_in", "closed_out")), "negative")
    partial = rec["deferred"]+[item["base"] for item in rec["hits"]]
    check(len(set(partial)) == len(partial) and all(lo <= b <= hi and (b-lo) % stride == 0
          and (not skip or (b-1) % skip) and eligible(b, w) for b in partial), "out of range")
    check(rec["cases"] == rec["closed_in"]+rec["closed_out"]+len(partial), "unaccounted cases")
    for hit in rec["hits"]:
        check(hit["inserted_digit"] in eligible(hit["base"], w)
              and hit["schedule"] == w, "hit metadata")


def request(binary, mode, specs, threads):
    text = "".join(" ".join(map(str, spec))+"\n" for spec in specs)
    return parse(command(binary, text, mode, threads=threads), specs)


def parse(lines, specs, retain=False):
    answers, hits, deferred = [], [], []
    for line in lines:
        kind, *fields = line.split()
        check(len(answers) < len(specs), "extra output")
        spec = specs[len(answers)]
        if kind == "H":
            b, d, width, *seed = map(int, fields)
            check(len(seed) == 2*width, "wrong width")
            row, _ = certify(b, spec[0], d, tuple(seed))
            if not retain:
                row.pop("digits")
            hits.append(row)
        elif kind == "?":
            b, z, width = map(int, fields)
            check(z == width == 0, "deferred protocol")
            deferred.append(b)
        else:
            check(kind == "R", "protocol")
            w, *rest = fields
            lo, hi, stride, skip, limit, cases, targets, ni, no, ci, co, count = map(int, rest)
            check(count == len(hits)+len(deferred), "lost case")
            rec = dict(range=[w, lo, hi, stride, skip, limit], cases=cases, targets=targets,
                       inward=ni, outward=no, closed_in=ci, closed_out=co, hits=hits, deferred=deferred)
            validate(spec, rec)
            answers.append(rec)
            hits, deferred = [], []
    check(len(answers) == len(specs) and not hits and not deferred, "short answer")
    return answers


def retry(w, b):
    cap = 25000000
    if w == "01010101" and b in (1601, 2301):
        cap = 180000000
    return w, b, b, 1, 0, cap


def pending(rows):
    return [retry(row["range"][0], b) for row in rows for b in row["deferred"]]


def scan(binary, mode, jobs):
    rows = request(binary, mode, list(plan()), jobs)
    tasks = pending(rows)
    print(mode, "second pass over", len(tasks), "cases", flush=True)

    def run(task):
        return request(binary, mode, [task], 1)[0]

    # A few unusually large cases run alone to limit peak memory.
    with ThreadPoolExecutor(min(6, jobs)) as pool:
        futures = {s: pool.submit(run, s) for s in tasks if s[-1] <= 25000000}
    second = [futures[s].result() if s in futures else run(s) for s in tasks]
    return dict(ranges=rows, reruns=second)


def compare(methods):
    totals = Counter()
    for mode in MODES:
        ranges, second = methods[mode]["ranges"], methods[mode]["reruns"]
        for specs, records in ((list(plan()), ranges), (pending(ranges), second)):
            check(len(specs) == len(records), "missing batches")
            for spec, rec in zip(specs, records):
                validate(spec, rec)
        check(not pending(second), "resource stop is not a decision")
        actual = {(hit["base"], hit["schedule"]): hit["length"]//2
                  for rec in ranges+second for hit in rec["hits"]}
        check(actual == EXPECTED and len(actual) == sum(len(r["hits"]) for r in ranges+second),
              f"{mode}: unexpected witness list {actual}")
        if mode == MODES[0]:
            for rec in ranges:
                w = rec["range"][0]
                for k in ("cases", "targets"):
                    totals[f"p{len(w)}_g{w.count('1')}_{k}"] += rec[k]
    return dict(sorted(totals.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", action="store_true", help="rerun both C++ searches")
    parser.add_argument("--jobs", default=8, type=int)
    parser.add_argument("--bin-dir", type=Path, default=ROOT / "build/native")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1 or args.write and not args.scan:
        parser.error("--jobs must be positive, --write requires --scan")
    if args.scan:
        methods = {m: scan(args.bin_dir/"return_search", m, args.jobs) for m in MODES}
    else:
        methods = json.loads(REPORT.read_bytes())["methods"]
    totals = compare(methods)
    store(REPORT, dict(totals=totals, methods=methods), args.write)
    print("Checked both methods and all deferred cases.", totals)


if __name__ == "__main__":
    main()
