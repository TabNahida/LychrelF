"""Exhaust eight-step growing-word returns in bases through 8191."""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf import paired  # noqa: E402
from scripts import center_minima as earlier  # noqa: E402
from scripts.decimal_streams import trim  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402
from scripts.seven_exterior import native  # noqa: E402

REPORT = ROOT/"results/eight_returns.json"
ROWS = ROOT/"results/eight_returns.txt"
SOURCES = ("ordinary_catalog", "paired_seeds", "return_seeds", "short_cycles",
           "center_powers", "eight_examples", "deep_centers")
BOUND = 8191
LARGE = (1676, 2667, 4336, 4376, 4418, 6359, 6401, 6407, 6458, 7176, 7326, 7926)
MODES = ("interval", "packed")
FIELDS = ("base", "graphs", "vertices", "edges", "gaps", "exterior", "flat", "quad",
          "reduced", "seams", "centers", "closed", "unreachable", "large", "pending")


def known():
    first = {s: [b for b in v if b <= BOUND]
             for s, v in earlier.minima()["first"].items()}
    hit = {b for v in first.values() for b in v}
    direct = {}
    for name in SOURCES:
        for row in earlier.read(name)["entries"]:
            b = row["base"]
            if row["period"] == 8 and b <= BOUND:
                check(b not in hit and 0 < row["growth"] <= 4 and row["length"] > 0,
                      "unexpected witness")
                direct.setdefault(b, []).append([name, row["growth"], row["length"],
                                                row["seed_sha256"]])
    first["8"] = sorted(direct)
    return first, {str(b): direct[b] for b in sorted(direct)}


def negatives():
    first, _ = known()
    return sorted(set(range(17, BOUND+1)) - set(first["4"]) - set(first["8"]))


def batches():
    """Separate the largest cases, both for memory and for optional cache reuse."""
    normal = [b for b in negatives() if b not in LARGE]
    for i in range(0, len(normal), 100):
        yield normal[i:i+100]
    for b in LARGE:
        yield [b]


def batch(folder, cache, bases, mode):
    cap = 150_000_000 if 7585 in bases else 65_000_000
    request = "".join(f"{b}\n" for b in bases)
    return native(folder/"eight_returns", (mode, str(cap)), request, cache)


def parse(text, bases):
    rows = {}
    for line in text.splitlines():
        a = tuple(map(int, line.split()))
        check(len(a) == len(FIELDS) and min(a) >= 0 and a[0] not in rows, "native row")
        check(a[-1] == 0 and a[8]+a[11]+a[12] == 38 and 0 < a[1] <= 21, "incomplete")
        rows[a[0]] = a
    check(sorted(rows) == sorted(bases), "missing base")
    return rows


def search(folder, cache, workers):
    groups = list(batches())
    out = {mode: {} for mode in MODES}

    def run(job):
        group, mode = job
        return mode, parse(batch(folder, cache, group, mode), group)

    def absorb(items):
        for mode, result in items:
            out[mode].update(result)

    normal = ((g, mode) for g in groups if len(g) > 1 for mode in MODES)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        absorb(pool.map(run, normal))
    absorb(run((g, mode)) for g in groups if len(g) == 1 for mode in MODES)
    return combine(out["interval"], out["packed"])


def combine(left, right):
    check(left.keys() == right.keys(), "different base sets")
    lines = []
    for b in sorted(left):
        a, c = left[b], right[b]
        check(all(x == y for i, (x, y) in enumerate(zip(a, c)) if i not in (3, 5)),
              f"transition sets disagree at {b}")
        lines.append(" ".join(map(str, (*a, c[3], c[5])))+"\n")
    return "".join(lines)


def small():
    """The two bases where earlier negative results stopped at five."""
    rows = []
    for b in (4, 11):
        for g in range(1, 6):
            for bits in paired.schedules(b, 8, g):
                graph = {}
                queue, seen = [()], {()}
                pattern = paired.modes(bits)
                for x in queue:
                    adj = graph[x] = list(paired.exterior_steps(b, pattern, x))
                    for y in adj:
                        if y not in seen:
                            seen.add(y)
                            queue.append(y)
                check(not trim(graph)[0], "live exterior")
                rows.append([b, bits, len(seen), sum(map(len, graph.values()))])
    return rows


def shapes():
    """Quotients for schedules and neutral strips."""
    schedules, strips = set(), set()
    for bits in product("01", repeat=8):
        s = "".join(bits)
        if 1 <= s.count("1") <= 4:
            schedules.add(min(s[j:]+s[:j] for j in range(8)))
        other = "".join("1" if d == "0" else "0" for d in s)
        strips.add(min(t[j:]+t[:j] for j in range(0, 8, 2) for t in (s, other)))
    check(len(schedules) == 22 and "01010101" in schedules and len(strips) == 38, "orbits")
    return sorted(schedules), sorted(strips)


def verify(data):
    first, direct = known()
    have = sorted(first["4"]+first["8"])
    check(len(have) == len(set(have)) == 65, "eight-step count")
    lines, other, total = [], [], Counter()
    for line in data.splitlines():
        fields = tuple(map(int, line.split()))
        check(len(fields) == len(FIELDS)+2 and min(fields) >= 0, "field count")
        lines.append(" ".join(map(str, fields[:-2])))
        other.append(" ".join(map(str, (*fields[:3], fields[-2], fields[4], fields[-1],
                                       *fields[6:-2]))))
        total.update(dict(zip(FIELDS+("packed_edges", "packed_exterior"), fields)))
    bases = negatives()
    a, b = parse("\n".join(lines), bases), parse("\n".join(other), bases)
    check(data == combine(a, b), "row order")
    check(len(a) == 8112 and sorted(k for k in a if a[k][13]) ==
          [k for k in LARGE if k not in (4418, 6458)], "large cases")
    schedules, strips = shapes()
    minimal = sorted(x for v in first.values() for x in v)
    check(len(minimal) == len(set(minimal)) == 75, "overlapping minimum sets")
    counts = []
    for limit in (4096, BOUND):
        least = [x for x in minimal if x <= limit]
        counts.append([limit, sum(x <= limit for x in have),
                       sum(x <= limit for x in first["8"]), len(least), sum(x % 2 for x in least)])
    total.pop("base")
    return dict(through=BOUND, first=first, eight=have, direct=direct,
                count_columns=["through", "eight", "first_eight", "any", "odd_any"],
                counts=counts, low=small(), schedules=schedules, neutral=strips,
                columns=list(FIELDS)+["packed_edges", "packed_exterior"],
                rows=len(a), totals=dict(total), sha256=sha256(data.encode()).hexdigest())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--search", action="store_true")
    p.add_argument("--write", action="store_true")
    p.add_argument("--native", type=Path, default=ROOT/"build/native")
    p.add_argument("--cache", type=Path)
    p.add_argument("--workers", type=int, choices=(1, 2), default=1)
    args = p.parse_args()
    if args.write and not args.search:
        p.error("--write requires --search")
    data = search(args.native, args.cache, args.workers) if args.search else ROWS.read_text()
    results = verify(data)
    store(REPORT, results, args.write)
    if args.write:
        ROWS.write_text(data)
    else:
        check(ROWS.read_text() == data, "different work counts")
    print(f"{results['rows']} exclusions from base 17, {len(results['eight'])} eight-step "
          f"bases, {len(results['first']['8'])} with minimum eight")


if __name__ == "__main__":
    main()
