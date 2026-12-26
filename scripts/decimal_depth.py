"""Sharp long decimal end agreements. See docs/decimal-depth.md."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.paired import local, modes  # noqa: E402
from scripts import decimal_record, return_frames  # noqa: E402
from scripts.decimal_ends import canonical  # noqa: E402
from scripts.endpoint_counts import count_schedules  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402
from scripts.seven_exterior import native  # noqa: E402

REPORT = ROOT/"results/decimal_depth.json"
OLD = ROOT/"results/decimal_ends.json"
LIMIT = 47
WIDTH = decimal_record.WIDTH
EXAMPLE = (34, 14)
MEASURES = ("schedules", "skipped", "roots", "height", "work", "widest", "terminal")
SPECIAL = {EXAMPLE: 6, (42, 18): 4, (44, 18): 3}


def periods(limit):
    """Only these cyclic schedules need not have a finite depth."""
    result = {}
    for row in return_frames.certificate():
        if row["base"] != 10:
            continue
        p = row["period"]
        bits = "".join(str(t[0]) for t in row["shifts"])
        for k in range(1, limit//p+1):
            pg = p*k, row["growth"]*k
            value = canonical(bits*k)[0]
            check(result.setdefault(pg, value) == value, "two cyclic schedules at one size")
    return result


def unpack(bits, word):
    out = []
    for c, letter in zip(bits, word, strict=True):
        u = ord(letter)-97
        check(c in "01" and 0 <= u < (4 if c == "0" else 22), "invalid cut")
        out.append((-(u//2) if c == "0" else u//2-1, u % 2))
    return tuple(out)


def extendible(bits, word):
    """One more closed row, with no lookahead and no restriction on the middle."""
    reach = {q: 1 << q for q in range(19)}
    for m, state in zip(modes(bits), unpack(bits, word), strict=True):
        step = local(10, m, state)
        after = {}
        for q, starts in reach.items():
            for r, _, _, _ in step.get(q, []):
                after[r] = after.get(r, 0) | starts
        if not after:
            return False
        reach = after
    return any(starts >> q & 1 for q, starts in reach.items())


def parse(text, pg):
    *lines, final = text.splitlines()
    kind, p, g, *data = final.split()
    check(kind == "D" and (int(p), int(g)) == pg, "wrong period or growth")
    stats = dict(zip(MEASURES, map(int, data), strict=True))
    ends = []
    for line in lines:
        tag, s, word = line.split()
        check(tag == "F" and (len(s), s.count("1")) == pg and s == canonical(s)[0],
              "unexpected terminal schedule")
        unpack(s, word)
        ends.append([s, word])
    check(len(ends) == stats["terminal"] and ends == sorted(ends), "terminal count or order")
    return stats, ends


def run(folder, cache, pg, omit, threads):
    p, g = pg
    request = f"{p} {g} {WIDTH} {threads} {omit}\n"
    suffix = "_wide" if 2*p+3*g > 128 else ""
    pair = []
    for prefix in ("", "audit_"):
        path = folder/(prefix+"decimal_depth"+suffix)
        pair.append(parse(native(path, (), request, cache, threads), pg))
    (direct, a), (back, b) = pair
    check(a == b, "different terminal cuts")
    return dict(period=p, growth=g, direct=direct, inverse=back), a


@cache
def census(limit):
    counts = count_schedules(limit, 10, first=2)
    prior = json.loads(OLD.read_text())
    check(prior["through"] == 33 and prior["schedules"] == 285297 and
          sum(n for (p, _), n in counts.items() if p <= 33) == prior["schedules"],
          "previous search")
    cycles = periods(limit)
    check(sorted(s for (p, g), s in cycles.items() if p <= 33) ==
          sorted(prior["cyclic_schedules"]), "earlier cycles")
    return counts, cycles


def search(folder, cache, workers):
    counts, cycles = census(LIMIT)
    todo = [pg for pg in counts if pg[0] > 33]
    result = {}

    def visit(pg):
        print("Depth", *pg, flush=True)
        return run(folder, cache, pg, cycles.get(pg, "-"), min(workers, SPECIAL.get(pg, 1)))

    # Keep the large searches separate from the small simultaneous scans.
    rest = [pg for pg in todo if pg not in SPECIAL]
    with ThreadPoolExecutor(min(workers, 3)) as pool:
        result.update(zip(rest, pool.map(visit, rest), strict=True))
    for pg in SPECIAL:
        result[pg] = visit(pg)
    return dict(through=LIMIT, threshold=WIDTH+1, schedules=sum(counts.values()),
                prior_sha256=sha256(OLD.read_bytes()).hexdigest(),
                cycles=[cycles[pg] for pg in sorted(cycles)],
                scan=[result[pg][0] for pg in todo],
                terminals=[t for pg in todo for t in result[pg][1]])


def verify(r):
    counts, cycles = census(LIMIT)
    check(r["through"] == LIMIT and r["threshold"] == WIDTH+1 and
          r["prior_sha256"] == sha256(OLD.read_bytes()).hexdigest(), "search domain")
    check(len(counts) == 299 and r["schedules"] == sum(counts.values()) == 113398943 and
          r["cycles"] == [cycles[pg] for pg in sorted(cycles)], "cyclic classes")
    for pg, row in zip((pg for pg in counts if pg[0] > 33), r["scan"], strict=True):
        check((row["period"], row["growth"]) == pg, "coverage")
        a, b = row["direct"], row["inverse"]
        check(a["roots"] == b["roots"] and abs(a["height"]-b["height"]) <= 1, "audit")
        for stats in (a, b):
            check(set(stats) == set(MEASURES) and all(type(x) is int for x in stats.values())
                  and stats["schedules"] == counts[pg] <= stats["roots"] and
                  stats["skipped"] == int(pg in cycles), "endpoint count")
            h = stats["height"]
            check(0 <= h <= stats["work"] <= 150_000_000_000 and
                  0 <= stats["widest"] <= min(20_000_000, stats["work"]), "layer statistics")
            check((h > 0) == (stats["skipped"] < stats["schedules"]) ==
                  (stats["widest"] > 0) == (stats["work"] > 0), "empty search")
            if pg == EXAMPLE:
                check(h == WIDTH and stats["terminal"] == 127, "extremal row")
            else:
                check(h <= 2785 and not stats["terminal"], "unexpected extremal period")
    for name, total in (("direct", 12239965601), ("inverse", 9607351084)):
        other = [row[name]["height"] for row in r["scan"] if row[name]["height"] != WIDTH]
        check(max(other) == 2785 and sum(row[name]["work"] for row in r["scan"]) == total,
              "depth or path totals")
    terms = r["terminals"]
    check(len(terms) == len(set(map(tuple, terms))) == 127 and terms == sorted(terms), "terminal count or order")
    expected = canonical(decimal_record.BITS)[0]
    for s, word in terms:
        check(s == expected and not extendible(s, word), "unresolved extension")
    decimal_record.record(decimal_record.DIGITS.read_text().strip())


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--threads", type=int, default=6)
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    a = ap.parse_args()
    if a.threads < 1 or a.write and not a.search:
        ap.error("positive thread count required, --write needs --search")
    r = (search(a.bin_dir, a.cache, a.threads) if a.search else json.loads(REPORT.read_text()))
    verify(r)
    store(REPORT, r, a.write)
    print("Verified 21,144 matching digit pairs and a sharp threshold through", LIMIT)


if __name__ == "__main__":
    main()
