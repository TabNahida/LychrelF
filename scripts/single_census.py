"""Single-overflow returns beyond the original short-period tables.

Only C++ searches the graphs. Python counts the fractions, audits batch
coverage, verifies both modes' returned words and replays the seed proofs.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import return_minima as scan  # noqa: E402
from scripts.return_seeds import certify, check, command, formal, read_chunks, store  # noqa: E402

REPORT = ROOT / "results/single_census.json"
SEEDS = ROOT / "results/single_seeds.json"
LEAN = ROOT / "results/single_lean.json"
PERIODS = (4, 6, 8, 10, 11, 12, 13)
MODES = scan.MODES


def plan():
    return [("0"*(p-1)+"1", 4, 10_000_001, 1, 0, 150_000) for p in PERIODS]


def retries(rows, mode):
    def limit(w):
        return 5_000_000 if len(w) == 12 and mode == "interval" else 6_500_000
    return [(w, b, b, 1, 0, limit(w)) for row in rows for w in [row["range"][0]]
            for b in row["deferred"]]


def run(binary, mode, jobs):
    def batch(specs, threads):
        text = "".join(" ".join(map(str, line))+"\n" for line in specs)
        lines = command(binary, text, mode, threads=threads)
        return scan.parse(lines, specs, retain=True)

    first = batch(plan(), jobs)
    more = retries(first, mode)
    print(mode, "second pass over", len(more), "cases", flush=True)
    with ThreadPoolExecutor(min(jobs, 5)) as pool:
        second = list(pool.map(lambda task: batch([task], 1)[0], more))
    return dict(ranges=first, reruns=second)


def review(methods):
    canonical = None
    for mode in MODES:
        first, second = methods[mode]["ranges"], methods[mode]["reruns"]
        for specs, records in ((plan(), first), (retries(first, mode), second)):
            check(len(records) == len(specs), "missing batch")
            for spec, rec in zip(specs, records):
                scan.validate(spec, rec)
        check(not retries(second, mode), "unresolved single-overflow case")
        hits = [hit for row in first+second for hit in row["hits"]]
        widths = {(hit["period"], hit["base"]): hit["length"] for hit in hits}
        check(len(widths) == len(hits), "duplicate hit")
        if canonical is None:
            canonical = widths
        else:
            check(widths == canonical, "the searches disagree")
    table = []
    for row in methods[MODES[0]]["ranges"]:
        p = len(row["range"][0])
        bases = sorted(b for period, b in canonical if p == period)
        table.append(dict(period=p, eligible_bases=row["cases"], fractions=row["targets"],
                          hits=len(bases), odd=sum(b % 2 for b in bases), bases=bases))
    return dict(through=10_000_001, table=table, methods=methods)


def primary(hits):
    archived = {entry["base"] for entry in
                json.loads((ROOT/"results/ordinary_catalog.json").read_bytes())["entries"]}
    witnesses = {}
    for hit in hits:
        b = hit["base"]
        if b not in archived:
            check(b not in witnesses, "duplicate base")
            witnesses[b] = hit
    return dict(entries=[witnesses[b] for b in sorted(witnesses)])


def split(methods):
    hits = []
    for mode in MODES:
        for record in methods[mode]["ranges"]+methods[mode]["reruns"]:
            for row in record["hits"]:
                if mode == MODES[0]:
                    hits.append(row.copy())
                row.pop("digits")
    return review(methods), primary(hits)


def verify(data, report):
    hits = [hit for row in report["methods"][MODES[0]]["ranges"]+
            report["methods"][MODES[0]]["reruns"] for hit in row["hits"]]
    check(primary(hits)["entries"] == [{k: v for k, v in row.items() if k != "digits"}
                                       for row in data["entries"]], "wrong witness list")
    for row in data["entries"]:
        actual, _ = certify(row["base"], row["schedule"], row["inserted_digit"],
                            read_chunks(row["digits"]))
        check(row == actual, "witness changed")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--scan", action="store_true")
    p.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    p.add_argument("--jobs", type=int, default=8)
    p.add_argument("--lean", action="store_true")
    p.add_argument("--keep", type=Path)
    p.add_argument("--write", action="store_true")
    p.add_argument("--base", type=int)
    args = p.parse_args()
    if args.jobs < 1 or args.keep and not args.lean or args.write and not (args.lean or args.scan):
        p.error("positive job count, --keep with --lean, --write with --scan or --lean")
    if args.scan:
        report, data = split({m: run(args.bin_dir/"return_search", m, args.jobs) for m in MODES})
    else:
        report = review(json.loads(REPORT.read_bytes())["methods"])
        data = json.loads(SEEDS.read_bytes())
    verify(data, report)
    store(REPORT, report, args.write and args.scan)
    store(SEEDS, data, args.write and args.scan)
    if args.base:
        rows = [r for r in data["entries"] if r["base"] == args.base]
        check(len(rows) == 1, "base outside this supplement")
        print(",".join(rows[0]["digits"]))
    else:
        print("Checked both sweeps and", len(data["entries"]), "additional bases")
    if args.lean:
        with TemporaryDirectory() as tmp:
            record = formal(data, args.keep or Path(tmp), "SingleSeeds")
        store(LEAN, record, args.write)


if __name__ == "__main__":
    main()
