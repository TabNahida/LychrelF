"""One overflow in nine additions, up to and including base one billion.

Use two disjoint progressions, both carry algorithms and larger repeat
searches for every undecided case. Only the new seed is stored here.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import return_minima as search  # noqa: E402
from scripts.return_seeds import certify, check, command, formal, read_chunks, store  # noqa: E402

REPORT = ROOT/"results/nine_census.json"
SEEDS = ROOT/"results/nine_seeds.json"
LEAN = ROOT/"results/nine_lean.json"
WORD = search.WIDE
BOUND = 1_000_000_000
PASSES = ((6_500_000, 4), (35_000_000, 2), (130_000_000, 1))
ORBIT_CAP = 200_000_000


def plan():
    return [(WORD, 50, BOUND, 49, 0, 200_000), (WORD, 5330, BOUND, 5329, 49, 200_000)]


def pending(rows):
    return [b for row in rows for b in row["deferred"]]


def retry(rows, limit):
    return [(WORD, b, b, 1, 0, limit) for b in pending(rows)]


def run(folder, mode, jobs):
    def batch(specs, n):
        text = "".join(" ".join(map(str, spec))+"\n" for spec in specs)
        lines = command(folder/"return_search", text, mode, threads=n)
        return search.parse(lines, specs, retain=True)

    rows = batch(plan(), jobs)
    passes = [rows]
    for cap, threads in PASSES:
        tasks = retry(rows, cap)
        print(mode, "limit", cap, "cases", len(tasks), flush=True)
        with ThreadPoolExecutor(min(jobs, threads)) as pool:
            rows = list(pool.map(lambda task: batch([task], 1)[0], tasks))
        passes.append(rows)
    quotient = []
    for b in pending(rows):
        lines = subprocess.check_output([folder/"return_orbits", str(b), WORD, str(ORBIT_CAP),
                                         "in", mode], text=True).splitlines()
        quotient.append(exhausted(b, lines))
    return compact(passes, quotient)


def exhausted(b, lines):
    check(len(lines) == 1, "unexpected orbit result")
    kind, count = lines[0].split()
    check(kind == "E" and 0 < int(count) <= ORBIT_CAP, "orbit search did not exhaust")
    return dict(base=b, direction="in", limit=ORBIT_CAP, visited=int(count))


def compact(passes, quotient):
    # Keep all hits once. Singleton lines are stored in deferred-base order.
    hits = [hit for rows in passes for row in rows for hit in row["hits"]]
    digits = {hit["base"]: hit.pop("digits") for hit in hits}
    batches = []
    for rows in passes[1:]:
        counts = []
        for rec in rows:
            outcome = ("hit" if rec["hits"] else "retry" if rec["deferred"]
                       else "in" if rec["closed_in"] else "out")
            counts.append(f"{rec['range'][1]} {rec['inward']} {rec['outward']} {outcome}")
        batches.append(dict(records=counts, hits=[hit for rec in rows for hit in rec["hits"]]))
    return dict(ranges=passes[0], reruns=batches, quotient=quotient), digits


def review(method):
    rows = method["ranges"]
    check(len(rows) == len(plan()) and len(method["reruns"]) == len(PASSES), "incomplete plan")
    for spec, row in zip(plan(), rows):
        search.validate(spec, row)
    hits = [hit for row in rows for hit in row["hits"]]
    todo = pending(rows)
    for group, (cap, _) in zip(method["reruns"], PASSES):
        records = group["records"]
        check(len(records) == len(todo), "incomplete pass")
        remaining, found = [], []
        for b, record in zip(todo, records):
            base, ni, no, kind = record.split()
            check(int(base) == b and 0 <= int(ni) <= cap and 0 <= int(no) <= cap and
                  kind in ("in", "out", "retry", "hit"), "wrong retry")
            if kind == "retry":
                remaining.append(b)
            elif kind == "hit":
                found.append(b)
        check([hit["base"] for hit in group["hits"]] == found, "missing hits")
        hits.extend(group["hits"])
        todo = remaining
    check([q["base"] for q in method["quotient"]] == todo, "unresolved case")
    for q in method["quotient"]:
        check(q == exhausted(q["base"], [f"E {q['visited']}"]), "wrong quotient")
    check(len(set(h["base"] for h in hits)) == len(hits), "duplicate hit")
    return {h["base"]: h for h in hits}


def summary(methods):
    tables = [review(methods[m]) for m in search.MODES]
    widths = [{b: h["length"] for b, h in table.items()} for table in tables]
    check(widths[0] == widths[1], "shortest widths differ")
    rows = methods["packed"]["ranges"]
    return dict(through=BOUND, eligible_bases=sum(r["cases"] for r in rows),
                middle_choices=sum(r["targets"] for r in rows), bases=sorted(widths[0]),
                rerun_columns="base inward outward outcome", methods=methods)


def supplementary(methods, digits):
    table = review(methods["packed"])
    return dict(entries=[dict(table[b], digits=digits[b]) for b in sorted(table)
                         if b > search.BOUND])


def verify(data, report):
    earlier = json.loads((ROOT/"results/return_seeds.json").read_bytes())
    words = [r for r in earlier["entries"] if r["schedule"] == WORD]+data["entries"]
    check([r["base"] for r in words] == report["bases"], "wrong nine-step seed list")
    for r in words:
        actual, _ = certify(r["base"], WORD, r["inserted_digit"], read_chunks(r["digits"]))
        check(r == actual, "changed seed")
    expected = {r["base"]: {k: v for k, v in r.items() if k != "digits"} for r in words}
    for mode in search.MODES:
        check(review(report["methods"][mode]) == expected, f"{mode} witness differs")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--scan", action="store_true")
    p.add_argument("--jobs", type=int, default=6)
    p.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    p.add_argument("--lean", action="store_true")
    p.add_argument("--keep", type=Path)
    p.add_argument("--write", action="store_true")
    p.add_argument("--base", type=int)
    args = p.parse_args()
    if args.jobs < 1 or args.keep and not args.lean or args.write and not (args.scan or args.lean):
        p.error("positive job count, --keep with --lean, --write with --scan or --lean")
    if args.scan:
        methods = {}
        for mode in search.MODES:
            methods[mode], digits = run(args.bin_dir, mode, args.jobs)
        data = supplementary(methods, digits)
    else:
        methods = json.loads(REPORT.read_bytes())["methods"]
        data = json.loads(SEEDS.read_bytes())
    report = summary(methods)
    verify(data, report)
    store(REPORT, report, args.scan and args.write)
    store(SEEDS, data, args.scan and args.write)
    if args.base is not None:
        entries = [e for e in data["entries"] if e["base"] == args.base]
        check(len(entries) == 1, "base outside this supplement")
        print(",".join(entries[0]["digits"]))
    else:
        print("Checked both methods through", BOUND, "in bases", report["bases"])
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = formal(data, args.keep or Path(tmp), "NineSeeds")
        store(LEAN, proof, args.write)


if __name__ == "__main__":
    main()
