"""Broader period bounds with all eligible growth schedules.

The period 13 exclusion is self-contained. The smaller even periods
refer to earlier runs for the nonalternating schedules in base four.
"""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import return_minima as search  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/return_periods.json"


def limits(mode):
    # The two search orders split their state budgets differently.
    last = 195_000_000 if mode == "interval" else 160_000_000
    return (2_500_000, 15_000_000, 56_000_000, last)


def plan(p):
    for w in search.schedules(p):
        g = w.count("1")
        if 2*g > p:
            continue
        if p == 13:
            yield w, 8191**2+1, 1_000_000_000, 8191**2, 0, 200_000
        elif p == 11:
            if g > 1:
                yield w, 530, 10_000_000, 529, 0, 60_000
                yield w, 7922, 10_000_000, 7921, 529, 60_000
        elif p == 10:
            if g > 1 and (g < 5 or "11" not in w):
                yield w, 4, 5000, 1, 0, 60_000
        elif p == 9:
            if g >= 3:
                yield w, 4, 10000, 1, 0, 60_000
        elif p == 8:
            if g == 3:
                yield w, 4, 20000, 1, 0, 60_000
        else:
            raise ValueError("unsupported period")


def next_pass(rows, cap):
    return [(r["range"][0], b, b, 1, 0, cap) for r in rows for b in r["deferred"]]


def wide(spec):
    w = spec[0]
    return len(w) == 13 or len(w) == 11 and w.count("1") == 5


def scan(p, folder, mode, jobs):
    def batch(specs, threads):
        binary = "return_search_wide" if wide(specs[0]) else "return_search"
        return search.request(folder/binary, mode, specs, threads)

    specs = list(plan(p))
    collected = {}
    for flag in (False, True):
        group = [s for s in specs if wide(s) == flag]
        if group:
            collected.update(zip(group, batch(group, jobs), strict=True))
    rows = [collected[s] for s in specs]
    passes = [rows]
    for cap in limits(mode):
        tasks = next_pass(rows, cap)
        if not tasks:
            break
        print(mode, "period", p, "limit", cap, len(tasks), "cases", flush=True)
        threads = min(jobs, 4) if cap == limits(mode)[0] else 1
        with ThreadPoolExecutor(threads) as pool:
            rows = list(pool.map(lambda s: batch([s], 1)[0], tasks))
        passes.append(rows)
    return passes


def review(p, methods):
    summary = Counter()
    expected = {8: {}, 9: {(3921, "001001001"): 32, (9213, "001001001"): 20},
                10: {(13, "0000101001"): 110}, 11: {}, 13: {}}[p]
    specs = list(plan(p))
    if p == 13:
        check(len(specs) == sum(comb(13, g)//13 for g in range(1, 7)) == 315, "necklace count")
    for mode in search.MODES:
        pending, hits = specs, []
        passes = methods[mode]
        check(0 < len(passes) <= len(limits(mode))+1, "pass count")
        for i, rows in enumerate(passes):
            check(pending and len(pending) == len(rows), "missing or extra cases")
            for spec, row in zip(pending, rows):
                search.validate(spec, row)
                hits.extend(row["hits"])
                if mode == search.MODES[0] and i == 0:
                    summary["cases"] += row["cases"]
                    summary["targets"] += row["targets"]
            pending = next_pass(rows, limits(mode)[i] if i < len(limits(mode)) else 0)
        check(not pending, "unresolved case")
        check(len(hits) == len(expected) and
              {(h["base"], h["schedule"]): h["length"] for h in hits} == expected,
              "unexpected search result")
    return dict(period=p, schedules=len({s[0] for s in specs}), **summary,
                bases=sorted(b for b, _ in expected), methods=methods)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", action="store_true")
    parser.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--period", type=int, choices=(8, 9, 10, 11, 13))
    args = parser.parse_args()
    if args.jobs < 1 or args.write and (not args.scan or args.period):
        parser.error("positive jobs, --write needs a full scan")
    old = {} if args.write else {r["period"]: r for r in json.loads(REPORT.read_bytes())}
    results = []
    for p in ([args.period] if args.period else (8, 9, 10, 11, 13)):
        if args.scan:
            methods = {m: scan(p, args.bin_dir, m, args.jobs) for m in search.MODES}
        else:
            methods = old[p]["methods"]
        row = review(p, methods)
        if not args.write:
            check(row == old[p], f"period {p} changed")
        print({k: v for k, v in row.items() if k != "methods"})
        results.append(row)
    if not args.period:
        store(REPORT, results, args.write)


if __name__ == "__main__":
    main()
