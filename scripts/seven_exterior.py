"""Complete exterior test in base 7 through 42 steps.

--search performs the native searches. Without this option, verify the
combinatorial counts, the open ends of the last layer, and the witnesses.
"""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from hashlib import sha256
import json
from math import gcd
import os
from pathlib import Path
import subprocess
import sys
from tempfile import NamedTemporaryFile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.paired import local, modes  # noqa: E402
from scripts import seven_record, return_frames  # noqa: E402
from scripts.endpoint_counts import count_schedules  # noqa: E402
from scripts.decimal_ends import canonical  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/seven_exterior.json"
FIRST_PASS = 7_000_000
REPEATED = 400_000_000
LAYER_LIMIT = 150_000_000_000
MAX_PERIOD = 42
SCAN = ["schedules", "alternating", "work", "height", "heads", "probes", "pending"]
RAW = ["height", "work", "widest", "last", "extensions"]
INVERSE = ["schedules", "height", "work", "extensions"]


def unpack(bits, x):
    state = []
    for char in bits:
        x, digit = divmod(x, 4 if char == "0" else 16)
        state.append((digit//2 - 1, digit % 2))
    check(not x, "excess cut bits")
    return tuple(state)


def fits(steps, cuts, mid, base_power):
    """Test a zero- or one-digit gap, including fixed-width zeros at later times."""
    for step, (a, d) in zip(steps, cuts, strict=True):
        place = base_power//7
        rev, tmp = 0, mid
        while place:
            tmp, digit = divmod(tmp, 7)
            rev += digit*place
            place //= 7
        mid += rev+a*base_power+d
        if step == "H":
            base_power *= 7
        if not 0 <= mid < base_power:
            return False
    return True


def open_steps(steps, cuts):
    """Do not identify the first and last sums beyond the matching ends."""
    rows = []
    viable = set(range(13))
    for mode, cut in zip(reversed(steps), reversed(cuts), strict=True):
        row = {}
        for q, options in local(7, mode, cut).items():
            moves = [(r, y) for r, y, _, _ in options if r in viable]
            if moves:
                row[q] = moves
        if not row:
            return
        rows.append(row)
        viable = row.keys()

    def join(i, q, path):
        if i == 0:
            yield path
        else:
            for r, y in rows[i-1][q]:
                yield from join(i-1, r, path+(y,))

    for q in viable:
        yield from join(len(rows), q, ())


def reject_last_layer(bits, terms):
    levels = [0, 0]

    def visit(pattern, cut, level):
        check(level < len(levels), "deeper open continuation")
        levels[level] += 1
        check(not fits(pattern, cut, 0, 1) and
              not any(fits(pattern, cut, n, 7) for n in range(7)), "feasible gap")
        for child in open_steps(pattern, cut):
            visit(pattern, child, level+1)

    for raw in terms:
        cuts = unpack(bits, int(raw, 16))
        for j in range(len(bits)):
            visit(modes(bits[j:]+bits[:j]), cuts[j:]+cuts[:j], 0)
    return levels


@lru_cache(maxsize=None)
def digest(path):
    return sha256(path.read_bytes()).digest()


def native(path, options, request, cache, threads=1):
    """Reuse complete local native jobs only when executable and input match."""
    key = sha256(digest(path)+repr((options, request)).encode()).hexdigest()
    if cache:
        cache.mkdir(parents=True, exist_ok=True)
        file = cache/key
        if file.exists():
            checksum, _, data = file.read_text().partition("\n")
            if checksum == sha256((key+data).encode()).hexdigest():
                return data
    data = subprocess.check_output([path, *options], text=True, input=request,
                                   env=dict(os.environ, OMP_NUM_THREADS=str(threads)))
    if cache:
        with NamedTemporaryFile(dir=cache, mode="w", delete=False) as temp:
            temp.write(sha256((key+data).encode()).hexdigest()+"\n"+data)
        Path(temp.name).replace(file)
    return data


def read_scan(text, pg, retry=None):
    p, g = pg
    pending, neutral, large = [], [], []
    *lines, last = text.splitlines()
    tag, a, b, *fields = last.split()
    check(tag == "R" and (int(a), int(b)) == pg, "range header")
    for line in lines:
        kind, s, *extra = line.split()
        check(len(s) == p and s.count("1") == g and set(s) <= {"0", "1"} and
              (not retry or retry == s), "wrong schedule")
        if kind == "?":
            check(not extra and s not in pending, "duplicate deferral")
            pending.append(s)
        elif kind == "N":
            c, = extra
            check(len(c) == p and set(c) <= {"0", "1"}, "bad neutral word")
            neutral.append(list(canonical(s, c)))
        elif kind == "B":
            work, depth = map(int, extra)
            large.append([s, work, depth])
        else:
            raise ValueError("unrecognized native output")
    stats = dict(zip(SCAN, map(int, fields), strict=True))
    check(len(pending) == stats["pending"] and len(neutral) <= stats["heads"], "graph totals")
    return dict(period=p, growth=g, **stats, neutral=sorted(neutral), large=large,
                deferred=sorted(pending))


def parse_lines(text, kind, fields):
    rows, terms = [], []
    for line in text.splitlines():
        tag, *values = line.split()
        if tag == "F":
            hi, lo = map(int, values)
            check(0 <= hi < 2**64 and 0 <= lo < 2**64, "invalid terminal word")
            terms.append(format((hi << 64)+lo, "x"))
        else:
            check(tag == kind, "layer header")
            if kind == "A":
                p, g, *values = values
                row = dict(period=int(p), growth=int(g))
            else:
                bits, *values = values
                row = dict(schedule=bits)
            row.update(zip(fields, map(int, values), strict=True))
            rows.append(row)
    return rows, terms


def through(bits):
    return len(bits), bits.count("1")


def jobs(n):
    return [(p, g) for p in range(3, n+1) for g in range((p+2)//3, p//2+1)]


def search(n, run, threads):
    def initial(pg):
        return read_scan(run("first", pg), pg)

    with ThreadPoolExecutor(threads) as pool:
        scan = list(pool.map(initial, jobs(n)))
    todo = sorted(s for row in scan for s in row["deferred"])
    retries, layers, raw = [], [], []
    for bits in todo:
        print("Checking", bits, flush=True)
        if bits == "001"*bits.count("1"):
            row = read_scan(run("retry", bits), through(bits), bits)
            check(not row["deferred"], "retry failed")
            retries.append(dict(schedule=bits, **row))
        else:
            rows, values = parse_lines(run("layers", bits), "U", RAW)
            check(len(rows) == 1 and rows[0]["schedule"] == bits, "wrong frontier")
            layers.extend(rows)
            if len(bits) == 41:
                check(len(values) == (rows[0]["extensions"] or rows[0]["last"]), "missing ends")
                if rows[0]["height"] == seven_record.WIDTH:
                    check(bits == seven_record.BITS, "unexpected maximal schedule")
                    raw = values
            else:
                check(not values, "unexpected last cuts")
    audit, reverse = parse_lines(run("audit", n), "A", INVERSE)
    check(reverse == raw, "different terminal cuts from the reverse calculation")
    return dict(through=n, scan=scan, retries=retries, layers=layers, audit=audit,
                terminals=raw, open_levels=reject_last_layer(seven_record.BITS, raw))


def verify(r):
    n = r["through"]
    check(n in (21, MAX_PERIOD), "unexpected range")
    counts = count_schedules(n)
    check(sum(counts.values()) == (1687 if n == 21 else 8749672), "schedule count")
    heights = {}
    heads = Counter()
    deferred = []
    stationary = []
    for pg, row in zip(jobs(n), r["scan"], strict=True):
        p, g = pg
        check((row["period"], row["growth"]) == pg and row["schedules"] == counts[pg],
              "endpoint coverage")
        check(row["alternating"] == int(2*g == p) and row["pending"] == len(row["deferred"]),
              "alternation or pending count")
        check(all(row[k] >= 0 for k in SCAN), "negative statistic")
        check(row["height"] <= row["work"] and
              len(row["neutral"]) <= row["heads"] <= row["probes"], "scan statistics")
        check(all(through(s) == pg and set(s) == {"0", "1"} for s in row["deferred"]) and
              all(through(s) == pg for s, _ in row["neutral"]), "wrong schedule")
        heights[pg] = row["height"]
        heads[pg] += row["heads"]
        deferred.extend(row["deferred"])
        stationary.extend(row["neutral"])
    check(len(deferred) == len(set(deferred)), "duplicate schedule")
    retries = sorted(s for s in deferred if s == "001"*s.count("1"))
    for bits, row in zip(retries, r["retries"], strict=True):
        check(row["schedule"] == bits and row["schedules"] == 1 and not row["pending"] and
              not row["deferred"] and FIRST_PASS < row["work"] <= REPEATED and
              (row["period"], row["growth"]) == through(bits) and
              len(row["neutral"]) <= row["heads"] <= row["probes"] and
              all(s == bits for s, _ in row["neutral"]), "incomplete cyclic test")
        heads[through(bits)] += row["heads"]
        stationary.extend(row["neutral"])
    others = sorted(set(deferred)-set(retries))
    for bits, row in zip(others, r["layers"], strict=True):
        pg = through(bits)
        check(row["schedule"] == bits and 0 < row["height"] <= row["work"] <= LAYER_LIMIT and
              0 < row["last"] <= row["widest"] <= row["work"] and
              row["extensions"] >= 0, "layer statistics")
        heights[pg] = max(heights[pg], row["height"])
    check(len(stationary) == len(set(map(tuple, stationary))) and
          all(list(canonical(s, c)) == [s, c] and len(s) == len(c) and
              set(c) <= {"0", "1"} for s, c in stationary),
          "neutral labels")
    old = json.loads((ROOT/"results/word_exterior.json").read_text())
    prior = next(x for x in old["bases"] if x["base"] == 7)
    check(sorted(row for row in stationary if len(row[0]) <= 21) == prior["stationary"] and
          not prior["moving"], "agreement with earlier unquotiented graphs")

    # The other periods have arithmetic constructions. For the upper bound
    # we need no projected cycle of *any* length when gcd(p,6)=1.
    filtered = [pair for pair in jobs(n) if gcd(pair[0], 6) == 1]
    for pg, row in zip(filtered, r["audit"], strict=True):
        check((row["period"], row["growth"]) == pg and row["schedules"] == counts[pg],
              "inverse endpoint count")
        check(not heads[pg] and 0 <= row["height"] <= row["work"] and
              abs(row["height"]-heights[pg]) <= 1,
              "cyclic head or inconsistent depth")
        top = n == MAX_PERIOD and pg == (41, 15)
        check(row["extensions"] == (600 if top else 0), "unfiltered layer")
        bound = 3160 if top else 1496
        check(max(heights[pg], row["height"]) <= bound, "upper bound")

    if n == MAX_PERIOD:
        long, = [a for a in r["layers"] if len(a["schedule"]) == 41 and a["height"] >= 3159]
        check(long["schedule"] == seven_record.BITS and long["height"] == 3160 and
              long["extensions"] == 600 and heights[41, 15] == 3160, "last layer")
        check(len(r["terminals"]) == len(set(r["terminals"])) == 600, "cut count")
        expected = [24600, 636]
        levels = reject_last_layer(seven_record.BITS, r["terminals"])
        check(r["open_levels"] == levels == expected, "open suffixes")
        check(len(others) == 9 and len(retries) == 3, "retry plan")
        check(sum(a["work"] for a in r["layers"]) == 42632092349 and
              sum(a["work"] for a in r["audit"]) == 1161576158 and
              sum(a["heads"] for a in r["scan"]) == 28 and
              sum(a["heads"] for a in r["retries"]) == 10, "search totals")
        check(len(stationary) == 31 and all(len(s) % 3 == 0 for s, c in stationary),
              "exterior classification")
    return_frames.certificate()
    seven_record.record(seven_record.DIGITS.read_text().strip())
    return sorted(stationary)


def runner(folder, cache, threads):
    def call(kind, item):
        options = ()
        binary = folder/"seven_exterior"
        if kind == "first":
            request = f"{item[0]} {item[1]} {FIRST_PASS}\n"
        elif kind == "audit":
            binary = folder/"audit_seven_ends"
            request = "".join(f"{p} {g}\n" for p, g in jobs(item) if gcd(p, 6) == 1)
        else:
            options = ("--"+kind,)
            cap = LAYER_LIMIT if kind == "layers" else REPEATED
            request = f"{item} {cap}\n"
        return native(binary, options, request, cache, threads)
    return call


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--small", action="store_true", help="fresh computation through 21")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    ap.add_argument("--threads", type=int, default=6)
    ap.add_argument("--cache", type=Path)
    a = ap.parse_args()
    if a.threads < 1 or a.write and (a.small or not a.search):
        ap.error("positive thread count required, --write needs full --search")
    n = 21 if a.small else MAX_PERIOD
    if a.search or a.small:
        report = search(n, runner(a.bin_dir, a.cache, a.threads), a.threads)
    else:
        report = json.loads(REPORT.read_text())
    check(report["through"] == n, "wrong upper bound")
    labels = verify(report)
    if not a.small:
        store(REPORT, report, a.write)
    print("Periods through", n, "with", len(labels), "neutral classes")


if __name__ == "__main__":
    main()
