"""Longer sweeps at even growth. Exhaustion is required at every negative."""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import return_minima as engine  # noqa: E402
from scripts.return_seeds import certify, check, read_chunks, store  # noqa: E402

REPORT = ROOT / "results/return_ranges.json"
PATTERN = "00010001"
HALF = "01010101"
# Search direction and hard limit on orbit representatives.
ORBITS = {
    1226: ("out", 14_000_000),
    1626: ("in", 32_000_000),
    1676: ("out", 760_000_000),
    1976: ("out", 14_000_000),
    2126: ("out", 14_000_000),
    21387: ("in", 99_000_000),
    92962: ("out", 95_000_000),
}
ACCEPT = {802: 116, 2313: 291, 11176: 19, 21387: 112, 41576: 20, 49201: 56,
          73999: 117, 94951: 34, 95660: 1440, 2076: 165}


def plan():
    for p, hi in [(8, 100_001), (9, 1_000_001)]:
        for w in engine.schedules(p):
            if w.count("1") == 2:
                yield w, 4, hi, 1, 0, 200_000
    # Only the even bases larger than 426 were missing at growth four.
    # In this range, half growth forces alternation.
    yield HALF, 428, 2312, 2, 0, 1_000_000


def follow(rows, mode, part):
    for row in rows:
        w = row["range"][0]
        for b in row["deferred"]:
            if w == HALF or b == 21387:
                continue
            limit = 6_500_000
            if part == 2:
                limit = 40_000_000 if len(w) == 9 else (55_000_000 if mode == "packed" else 60_000_000)
            yield w, b, b, 1, 0, limit


def normalize(b, lines):
    direction, cap = ORBITS[b]
    word = HALF if b < 2313 else PATTERN
    row = dict(base=b, schedule=word, direction=direction, limit=cap)
    kind, count = lines[-1].split()
    check(0 < int(count) <= cap, "representative count")
    row["visited"] = int(count)
    if kind == "E":
        check(len(lines) == 1, "bad exhaustion record")
        return row
    check(len(lines) == 2 and kind == "R" and lines[0].startswith("H "), "invalid orbit result")
    base, d, w, *seed = map(int, lines[0].split()[1:])
    check(b == base == 21387 and len(seed) == 2*w, "unexpected orbit witness")
    row["hit"], _ = certify(b, word, d, tuple(seed))
    return row


def sweep(folder, mode, jobs):
    records = {}
    specs = list(plan())
    for i, key in enumerate(("ranges", "second", "third")):
        records[key] = engine.request(folder/"return_search", mode, specs, jobs if i == 0 else 1)
        specs = list(follow(records[key], mode, i+1))
    records["quotient"] = []
    for b, (direction, cap) in ORBITS.items():
        w = HALF if b < 2313 else PATTERN
        print(mode, w, b, flush=True)
        lines = subprocess.check_output([folder/"return_orbits", str(b), w, str(cap), direction, mode],
                                        text=True).splitlines()
        records["quotient"].append(normalize(b, lines))
    return records


def verify(methods):
    representatives = {}
    for mode in engine.MODES:
        method = methods[mode]
        specs, unresolved, positive = list(plan()), set(), []
        for i, key in enumerate(("ranges", "second", "third")):
            rows = method[key]
            check(len(specs) == len(rows), "missing batch")
            deferred = set()
            for spec, row in zip(specs, rows):
                engine.validate(spec, row)
                positive.extend(row["hits"])
                deferred.update((spec[0], b) for b in row["deferred"])
            specs = list(follow(rows, mode, i+1)) if i < 2 else []
            unresolved.update(deferred-{(w, b) for w, b, *_ in specs})
        quotients = method["quotient"]
        check([q["base"] for q in quotients] == list(ORBITS), "quotient list")
        for q in quotients:
            b = q["base"]
            check((q["schedule"], b) in unresolved and 0 < q["visited"] <= q["limit"]
                  and (q["direction"], q["limit"]) == ORBITS[b], "invalid coverage")
            unresolved.remove((q["schedule"], b))
            if "hit" in q:
                hit = q["hit"]
                record, phases = certify(b, PATTERN, hit["inserted_digit"], read_chunks(hit["digits"]))
                check(b == 21387 and record == hit, "incorrect orbit witness")
                positive.append(hit)
                representatives[mode] = phases
        check(not unresolved, "resource stop remains")
        check(len(positive) == len(ACCEPT) and all(
            hit["schedule"] == (HALF if hit["base"] == 2076 else PATTERN) for hit in positive)
            and {hit["base"]: hit["length"]//2 for hit in positive} == ACCEPT, "wrong returns")
    a, b = (representatives[m] for m in engine.MODES)
    # A future meeting forces the growth schedules to line up. The
    # only surviving rotation of the middle digits is then four.
    for x, y in ((a, b), (b, a)):
        check(x[0][1] != y[0][1] and x[0][1] == y[4][1], "rotation test")
        j = next(i for i in range(112) if x[0][0][i] != y[4][0][i]
                 or x[0][0][-i-1] != y[4][0][-i-1])
        check(j == 38, "cross-rotation mismatch")
    totals = Counter()
    for rec in methods["interval"]["ranges"]:
        w = rec["range"][0]
        for k in ("cases", "targets"):
            totals[f"p{len(w)}_g{w.count('1')}_{k}"] += rec[k]
    return dict(totals=dict(sorted(totals.items())), offset_21387=38, methods=methods)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--scan", action="store_true")
    p.add_argument("--write", action="store_true")
    p.add_argument("--jobs", type=int, default=6)
    p.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    args = p.parse_args()
    if args.jobs < 1 or args.write and not args.scan:
        p.error("positive job count, --write requires --scan")
    if args.scan:
        methods = {m: sweep(args.bin_dir, m, args.jobs) for m in engine.MODES}
    else:
        methods = json.loads(REPORT.read_bytes())["methods"]
    store(REPORT, verify(methods), args.write)
    print("Checked both searches, including all unresolved first-pass cases.")


if __name__ == "__main__":
    main()
