"""Classify the bases of six-step growing-word returns.

--search runs the unbounded-width cut tests. Without that flag this
checks the bookkeeping, small-base graphs and independent seed proofs
against the saved report. The negative searches require the native code.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from math import gcd
from pathlib import Path
import subprocess
import sys
from tempfile import NamedTemporaryFile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import return_minima as runs, word_exterior as words  # noqa: E402
from scripts import short_cycles, six_examples, triple197, triple_spectrum  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT / "results/six_returns.json"
UPPER = 100001
PAIRS = ("000011", "000101", "001001")
ALT = "010101"
# Only a scheduling choice. All other deferred bases use the outward graph.
FORWARD = {14545, 18033, 31123, 50177, 72064, 89893, 90945, 92161}


def small(folder=None):
    """Check all binary four-step orders, and the extra six-step cases below nine."""
    cases = []
    for bits in ("0011", "0101", "0111", "1111"):
        cases.append((2, words.modes(bits), "-", bits.count("1")))
    for b in range(3, 9):
        for g in range(3, 5 if b <= 4 else 4):
            for x in product("01", repeat=6):
                bits = "".join(x)
                if bits.count("1") == g and min(bits[i:]+bits[:i] for i in range(6)) == bits:
                    cases.append((b, words.modes(bits), "-", g))
    # The native small-base solver starts at 3. The four binary
    # graphs have at most 16 vertices and are checked directly.
    raw = [None]*4 + words.native(folder, cases[4:]) if folder else [None]*len(cases)
    rows = []
    for (b, modes, _, g), expected in zip(cases, raw, strict=True):
        states, adj = words.graph(b, modes)
        v, e, cycles = words.audit(states, adj, g)
        if expected is not None:
            check((v, e, cycles) == expected, "small graph mismatch")
        check(all(len(c) == 1 for c in cycles), "nonstationary strip")
        check(not cycles or (b == 2 and g == 2) or (b != 2 and g == 3), "excess growth")
        if cycles:
            rows.append(dict(base=b, modes=modes, growth=g, loops=len(cycles)))
    return dict(schedules=len(cases), surviving=rows)


def run_plan(hi):
    return [(s, 3, hi, 1, 0, 180000) for s in ("000001", *PAIRS)] + [
        ("001011", 4, 4, 1, 0, 180000)]


def retry(rows):
    return [(r["range"][0], b, b, 1, 0, 15000000) for r in rows for b in r["deferred"]]


def single(folder, hi, threads):
    data = {}
    for mode in ("interval", "packed"):
        binary = folder / "return_search"
        rows = runs.request(binary, mode, run_plan(hi), threads)
        more = retry(rows)
        if more:
            rows += runs.request(binary, mode, more, threads)
        data[mode] = rows
    return data


def validate_single(data, hi):
    def inspect(rows):
        plan = run_plan(hi)
        todo = plan + retry(rows[:len(plan)])
        hits = []
        for i, (spec, row) in enumerate(zip(todo, rows, strict=True)):
            runs.validate(spec, row)
            check(i < len(plan) or not row["deferred"], "unclosed one-run case")
            hits.extend((h["base"], h["growth"]) for h in row["hits"])
        return sorted(hits)

    found = inspect(data["interval"])
    check(inspect(data["packed"]) == found, "one-run solvers disagree")
    return found


def batches(lo, hi, step):
    return [(i, min(hi, i+step-1)) for i in range(lo, hi+1, step)]


@lru_cache(maxsize=None)
def executable_digest(binary):
    return sha256(binary.read_bytes()).hexdigest()


def native(binary, args, cache=None):
    request = " ".join(map(str, args)) + "\n"
    if cache is None:
        return subprocess.check_output([binary], input=request, text=True)
    # Opt-in local checkpoints, bound to the actual binary and request.
    # Write only complete subprocess output, never a killed graph walk.
    folder = cache / binary.name / executable_digest(binary)
    folder.mkdir(parents=True, exist_ok=True)
    path = folder / ("-".join(map(str, args))+".txt")
    if path.is_file():
        digest, _, saved = path.read_text().partition("\n")
        if digest == sha256((request+saved).encode()).hexdigest():
            return saved
    data = subprocess.check_output([binary], input=request, text=True)
    with NamedTemporaryFile(dir=folder, mode="w", delete=False) as temp:
        temp.write(sha256((request+data).encode()).hexdigest() + "\n" + data)
    Path(temp.name).replace(path)
    return data


def search_many(binary, jobs, threads, cache=None):
    with ThreadPoolExecutor(threads) as pool:
        yield from pool.map(lambda j: native(binary, j, cache), jobs)


def neutral(hi, outputs):
    fields = ("cases", "closed", "exterior", "centers", "central_cuts",
              "joins", "meet_cuts", "hits")
    totals = {s: dict.fromkeys(fields, 0) for s in (*PAIRS, ALT)}
    found = []
    for (a, b), text in zip(batches(3, hi, 5000), outputs, strict=True):
        order = iter(totals)
        extra = []
        for line in text.splitlines():
            tag, *args = line.split()
            if tag == "H":
                base, s, c, odd, radius = args
                check(a <= int(base) <= b and s in PAIRS and len(c) == 6 and set(c) <= {"0", "1"}
                      and odd in ("0", "1") and int(radius) >= 0, "bad paired witness")
                extra.append([int(base), s, c, int(odd), int(radius)])
            else:
                check(tag == "R" and args[0] == next(order) and list(map(int, args[1:3])) == [a, b],
                      "incomplete range")
                s = args[0]
                values = dict(zip(fields, map(int, args[3:]), strict=True))
                check(all(h[1] == s for h in extra) and values["hits"] == len(extra), "lost hit")
                for key in fields:
                    totals[s][key] += values[key]
                found.extend(extra)
                extra = []
        check(next(order, None) is None and not extra, "missing schedule")
    return dict(totals=totals, hits=sorted(found))


def validate_neutral(record, hi):
    totals = record["totals"]
    check(set(totals) == {*PAIRS, ALT}, "neutral schedules")
    for s in PAIRS:
        row = totals[s]
        check(row["cases"] == hi-2 and row["hits"] == sum(h[1] == s for h in record["hits"]),
              "neutral coverage")
    t = totals[ALT]
    admissible = sum(gcd(n//gcd(n, 63), gcd(n, 63)) > 1 for n in range(2, hi))
    check(t["cases"] == admissible and t["centers"] == 32*admissible and
          t["centers"] == t["closed"]+t["joins"] and not t["hits"], "seam coverage")
    return sorted({x[0] for x in record["hits"]})


def stages(hi, deferred, index):
    if index == 0:
        return [("interval", "both", a, b, 180000) for a, b in batches(9, hi, 1000)]
    if index <= 2:
        return [("interval", "both", b, b, (2000000 if index == 1 else 20000000))
                for b in deferred]
    jobs = []
    for b in deferred:
        if b in FORWARD:
            jobs.append(("packed", "in", b, b, 205000000))
        else:
            jobs.append(("interval", "out", b, b, 1350000000 if b == 91925 else 420000000))
    return jobs


GROWTH_FIELDS = ("constant_bases", "constant_targets", "triple_bases", "triple_targets",
                 "empty", "closed_in", "closed_out", "hits", "pending", "inward", "outward")


def stage(jobs, outputs):
    totals = dict.fromkeys(GROWTH_FIELDS, 0)
    deferred, hits, large = [], [], []
    for spec, text in zip(jobs, outputs, strict=True):
        method, mode, a, b, cap = spec
        *lines, result = text.splitlines()
        check(result.split()[:6] == ["R", *map(str, spec)], "unexpected growth search")
        row = dict(zip(GROWTH_FIELDS, map(int, result.split()[6:]), strict=True))
        check(sum(row[k] for k in GROWTH_FIELDS[4:9]) == b+1-a, "unaccounted growth case")
        check(all(x >= 0 for x in row.values()), "negative count")
        points = set()
        for line in lines:
            mark, value = line.split()
            v = int(value)
            check(a <= v <= b and v not in points and mark in ("?", "H"), "extra case")
            points.add(v)
            (hits if mark == "H" else deferred).append(v)
        check(len(points) == row["hits"]+row["pending"], "missing base")
        for k, v in row.items():
            totals[k] += v
        if cap > 20000000:
            large.append(dict(base=a, method=method, direction=mode, cap=cap,
                              visited=row["inward"]+row["outward"]))
    return dict(**totals, positive=sorted(hits), deferred=sorted(deferred), large=large)


def growth(hi, run):
    deferred, records = [], []
    for i in range(4):
        jobs = stages(hi, deferred, i)
        if not jobs:
            break
        row = stage(jobs, run(i, jobs))
        deferred = row["deferred"]
        records.append(row)
    check(not deferred, "undecided three-digit cases")
    return records


def validate_growth(rows, hi):
    deferred, hits = [], []
    for i, row in enumerate(rows):
        check(i < 4, "unexpected growth stage")
        jobs = stages(hi, deferred, i)
        check(jobs and sum(row[k] for k in GROWTH_FIELDS[4:9]) ==
              sum(b+1-a for _, _, a, b, _ in jobs), "stage size")
        check(row["hits"] == len(row["positive"]) and row["pending"] == len(row["deferred"]),
              "stage metadata")
        bases = set(range(9,hi+1)) if not i else set(deferred)
        unknown = row["deferred"] + row["positive"]
        check(len(set(unknown)) == len(unknown) and set(unknown) <= bases, "stage range")
        check(row["constant_bases"] <= len(bases)-row["empty"] and
              row["triple_bases"] <= len(bases)-row["empty"], "target accounting")
        counts = [len(runs.eligible(b, ALT)) for b in bases]
        check((row["constant_bases"], row["constant_targets"]) ==
              (sum(map(bool, counts)), sum(counts)), "one-run target coverage")
        local = [triple_spectrum.count(b-1) for b in bases]
        check((row["triple_bases"], row["triple_targets"]) ==
              (sum(map(bool, local)), sum(local)), "nonconstant triple coverage")
        check(row["empty"] == sum(not runs.eligible(b, ALT) and not triple_spectrum.count(b-1)
                                  for b in bases), "empty target sets")
        if i == 3:
            check([(r["method"], r["direction"], r["base"], r["base"], r["cap"])
                   for r in row["large"]] == jobs, "large jobs")
            check(sum(r["visited"] for r in row["large"]) == row["inward"] + row["outward"],
                  "large job counts")
        else:
            check(not row["large"], "unexpected large jobs")
        hits.extend(row["positive"])
        deferred = row["deferred"]
    check(rows and not deferred, "incomplete growth-three coverage")
    return sorted(hits)


def census(hi, one, two, three, graphs):
    found = validate_single(one, hi)
    neutral_hits = validate_neutral(two, hi)
    main = validate_growth(three, hi)
    by_growth = {str(g): sorted(b for b, f in found if f == g) for g in (1, 2, 3)}
    by_growth["2"] = sorted(set(by_growth["2"]) | set(neutral_hits))
    by_growth["3"] = sorted(set(by_growth["3"]) | set(main))
    bases = sorted({b for row in by_growth.values() for b in row})
    check(main == [197], "unexpected alternating return")
    return dict(through=hi, bases=bases, by_growth=by_growth, small=graphs,
                single=one, neutral=two, alternating=three)


def search(folder, hi, threads, cache=None):
    one = single(folder, hi, threads)

    def paired(mode):
        jobs = [(mode, *pair) for pair in batches(3, hi, 5000)]
        return neutral(hi, search_many(folder / "six_neutral", jobs, threads, cache))

    two, audit = paired("interval"), paired("packed")
    # The two edge orders can cause different early exits in meet searches.
    # Compare the actual witnesses and coverage, not the work counters.
    validate_neutral(audit, hi)
    check(two["hits"] == audit["hits"], "neutral exterior solvers disagree")
    print("One- and two-digit searches and central interfaces completed", flush=True)

    def run(i, jobs):
        print("Alternating stage", i+1, "with", len(jobs), "jobs", flush=True)
        # Large jobs can use several GiB. The largest is processed alone.
        if i < 3:
            yield from search_many(folder / "six_growth", jobs, threads, cache)
        else:
            for job in jobs:
                print("Checking", job[2], job[1], flush=True)
                yield native(folder / "six_growth", job, cache)

    return census(hi, one, two, growth(hi, run), small(folder))


def verify(record):
    check(record["through"] == UPPER and record["small"] == small(), "bounds or small cases")
    regenerated = census(UPPER, record["single"], record["neutral"], record["alternating"], small())
    check(record == regenerated, "census mismatch")
    check(record["bases"] == [4, 11, 17, 77, 197, 668, 1172, 3921, 6022, 9213, 10113,
                              11908, 20189, 26083, 33473, 34742], "six-step list")
    check(sorted((b, s.count("1")) for b, s, *_ in six_examples.JOBS) ==
          sorted((b, int(g)) for g, bases in record["by_growth"].items() for b in bases),
          "census and witnesses disagree")
    six_examples.verify(six_examples.read())
    short_cycles.verify(short_cycles.read())
    triple197.data(triple197.read())
    triple_spectrum.verify()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--small", action="store_true", help="search through 1000 as a cross-check")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--bin-dir", type=Path, default=ROOT / "build/native")
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--cache", type=Path, help="reuse completed native jobs from a local folder")
    args = ap.parse_args()
    if args.threads < 1 or (args.write and (args.small or not args.search)):
        ap.error("threads must be positive and --write needs the full --search")
    if args.small:
        result = search(args.bin_dir, 1000, args.threads, args.cache)
        check(result["bases"] == [4, 11, 17, 77, 197, 668], "small census")
    else:
        result = (search(args.bin_dir, UPPER, args.threads, args.cache) if args.search else
                  json.loads(REPORT.read_text()))
        verify(result)
        store(REPORT, result, args.write)
    print("Bases through", result["through"], *result["bases"])


if __name__ == "__main__":
    main()
