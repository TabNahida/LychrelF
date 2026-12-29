"""Classify short decimal middles surviving two or three 53-step returns.

The default reads all saved multiple returns and replays the full integers.
--rebuild generates a fresh positive census on CUDA and uses the independent
CPU cut recurrence to review every first-round success. --cpu-through adds
a second exhaustive search through the specified middle length.
"""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
from math import prod
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_splices as s, decimal_double as double  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_centers.json"
RECORDS = ROOT/"results/decimal_centers.txt"
REFERENCES = (s.large, s.rounds.latest)
FIRST, LAST = 3, 8
PERIOD = s.PERIOD


def options(m):
    return 19**(m//2)*(10 if m % 2 else 1)


def split(m, q, upper=False):
    """An actual middle and the number of words producing its first image."""
    check(0 <= m <= 10 and 0 <= q < options(m), "middle key")
    left, right, factors = [], [], []
    for _ in range(m//2):
        q, v = divmod(q, 19)
        a = min(v, 9) if upper else max(0, v-9)
        left.append(str(a))
        right.append(str(v-a))
        factors.append(min(v+1, 19-v))
    center = str(q) if m % 2 else ""
    return "".join(left)+center+"".join(reversed(right)), prod(factors)


def code(word):
    key = int(word[len(word)//2]) if len(word) % 2 else 0
    for i in reversed(range(len(word)//2)):
        key = key*19+int(word[i])+int(word[-1-i])
    return key


def common(a, b):
    return next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))


def overlap(first, second):
    """Compare phases with the same three leading and trailing digits."""
    phase = {v[:3]+v[-3:]: i for i, v in enumerate(first)}
    result = []
    for t, y in enumerate(second):
        j = phase[y[:3]+y[-3:]]
        check(j == (t+9) % PERIOD, "phase alignment")
        x = first[j]
        result.append(min(common(x, y), common(x[::-1], y[::-1])))
    check(len(result) == PERIOD and (min(result), max(result)) == (45258, 45263),
          "common depths")
    return result


def review(source, raw, lo, hi, first=FIRST, whole=False):
    return s.db.run("decimal_splices", source.WIDTH, lo, hi, "--start", first, "--review", raw,
                    *(["--whole"] if whole else []), source=source.DIGITS)


def small(source, folder, first=2):
    """Use literal addition at the shallow cut separately."""
    file = folder/"shallow"
    s.db.run("decimal_splices", first, 0, 4, "--start", first, "--census", "--whole",
             source=source.DIGITS, output=file)
    out = s.db.run("decimal_splices", first, 0, 4, "--start", first,
                   "--review", file, "--whole", source=source.DIGITS)
    rows = [list(map(int, row.split()[1:])) for row in out.splitlines() if row.startswith("D ")]
    check(len(rows) == 5 and all(row[:2] == [m, PERIOD*options(m)] for m, row in enumerate(rows)),
          "short cuts")
    if first == 2:
        check(all(r[4:] == [0, 0, 0] for r in rows), "unexpected two-digit return")
    return [r[4:] for r in rows]


def compact(text):
    """The CPU review also prints two materialised middles. Keep just the keys."""
    out = []
    for line in text.splitlines():
        fields = line.split()
        if fields[0] == "S":
            check(len(fields) == 8 and all(a.isdigit() or a == "-" for a in fields[6:]),
                  "review format")
            out.append(" ".join(fields[:6]))
        else:
            check(fields[0] == "D" and len(fields) == 8, "missing totals")
            out.append(line)
    return "\n".join(out)+"\n"


def parse(text, depth, hi=LAST):
    rows = iter(text.splitlines())
    for m in range(hi+1):
        records = []
        prev = None
        for row in rows:
            fields = row.split()
            check(bool(fields), "empty record")
            if fields[0] == "D":
                check(len(fields) == 8, "totals format")
                k, n, first, same, both, exact, triple = map(int, fields[1:])
                check(k == m and n == (depth-FIRST+1)*PERIOD*options(m) and
                      0 <= same <= first <= n and len(records) == both <= first and
                      exact == sum(r[-1][:2] == "11" for r in records) <= same and
                      triple == sum(len(r[-1]) == 3 for r in records), "totals")
                break
            check(fields[0] == "S" and len(fields) == 6, "key format")
            d, t, k, q = map(int, fields[1:5])
            key, flags = (d, t, q), fields[5]
            check(FIRST <= d <= depth and 0 <= t < PERIOD and k == m and
                  0 <= q < options(m) and len(flags) in (2, 3) and not set(flags)-set("01") and
                  (prev is None or prev < key), "invalid key")
            prev = key
            records.append((*key, flags))
        else:
            raise ValueError("missing subtotal")
        yield dict(length=m, tested=n, sums=first, digits=same,
                   sums_twice=both, digits_twice=exact, sums_thrice=triple), records
    check(next(rows, None) is None, "trailing rows")


def literal(frame, d, m, q, flags):
    """Replay a representative with ordinary full-width addition."""
    middle, ways = split(m, q)
    word = frame[:d]+middle+frame[-d:]
    table, _, _ = s.run(word, 3*PERIOD)
    for i, (a, b, c) in enumerate(table):
        check((c >= d) == (i < len(flags)), "wrong return length")
        if c >= d:
            check((min(a, b) >= d) == (flags[i] == "1"), "digit flag")
    return middle, ways, table


def summarize(source, frames, data, folder, hi=LAST):
    stats, record = [], []
    exact = Counter()
    shared = {}
    for counts, returns in parse(data, source.WIDTH, hi):
        m = counts["length"]
        for d, t, q, flags in returns:
            middle, n, table = literal(frames[t], d, m, q, flags)
            shared[d, t, m, q] = flags
            if flags[:2] == "11":
                exact[m] += n
            if m == 4:
                x = frames[t][:d]+middle+frames[t][-d:]
                check(d == double.WIDTH and source is s.large and flags == "11" and
                      table[:2] == [(d, d, d)]*2 and table[2][-1] == d-7, "four digits")
                if t == 20:
                    check(x == double.DIGITS.read_text().strip(), "Lean input")
                record.append(dict(phase=t, key=q, outer=q % 19, inner=q//19, ways=n,
                                   first=middle, last=split(m, q, True)[0], after_159=table[2]))
        counts["starts_twice"] = exact[m]
        stats.append(counts)
    check(all(not v["sums_twice"] for v in stats[:4]), "short return")
    expected = [(20, 109, 30), (21, 217, 72), (22, 74, 8), (22, 335, 14)]
    check([(x["phase"], x["key"], x["ways"]) for x in record] ==
          (expected if source is s.large else []), "four-digit classification")
    check(stats[5]["digits_twice"] > 0, "five-digit example")
    summary = dict(reference=source.WIDTH, seed=s.db.digest(source.DIGITS),
                   shallow=small(source, folder), counts=stats, four=record)
    return summary, shared


def census(folder, source, cpu_through=-1, hi=LAST):
    lines = []
    for m in range(hi+1):
        file = folder/"hits"
        s.db.run("cuda_centers", FIRST, source.WIDTH, m, m, source=source.DIGITS, output=file)
        if m <= cpu_through:
            other = folder/"cpu"
            s.db.run("decimal_splices", source.WIDTH, m, m, "--start", FIRST, "--census",
                     source=source.DIGITS, output=other)
            check(s.db.digest(file) == s.db.digest(other), "exhaustive scans disagree")
        lines.append(compact(review(source, file, m, m)))
    return "".join(lines)


def distinct(samples, groups, depths, hi):
    """Use the shallowest admissible cut at a given total width.

    Moving a cut out by one pair folds its sum into the least significant
    base-19 digit of the key. Every successful word remains successful.
    With at least three digits at each end the phase at this cut is unique.
    """
    totals = []
    for index, (frames, group) in enumerate(zip(samples, groups, strict=True)):
        values = Counter()
        for (d, t, m, q), flags in group.items():
            if m > hi:
                continue
            if m+2 <= hi and d > FIRST:
                x = frames[t]
                shorter = group[d-1, t, m+2, 19*q+int(x[d-1])+int(x[-d])]
                check(len(shorter) >= len(flags) and
                      all(a <= b for a, b in zip(flags, shorter)), "nested cuts")
                continue
            # After alignment a common cut has identical ends in both references.
            if index and d <= depths[t]:
                continue
            n = split(m, q)[1]
            values["sums"] += n
            values["digits"] += n*(flags[:2] == "11")
            values["sums_thrice"] += n*(len(flags) == 3)
            values["digits_thrice"] += n*(flags == "111")
        totals.append(values)
    return {field: sum(r[field] for r in totals)
            for field in ("sums", "digits", "sums_thrice", "digits_thrice")}


def check_all(data, folder, hi=LAST):
    sources, groups, samples = [], [], []
    for source, rows in zip(REFERENCES, data, strict=True):
        frames = s.endpoints(source)
        summary, pairs = summarize(source, frames, rows, folder, hi)
        samples.append(frames)
        groups.append(pairs)
        sources.append(summary)
    depths = overlap(*samples)
    # On the common cuts, both scans enumerate exactly the same inputs.
    a, b = groups
    common_a = {(d, (t-9) % PERIOD, m, q): v for (d, t, m, q), v in a.items()
                if d <= depths[(t-9) % PERIOD]}
    common_b = {k: v for k, v in b.items() if k[0] <= depths[k[1]]}
    check(common_a == common_b, "same ends give different answers")
    text = "\n".join(data)
    return dict(min_depth=FIRST, max_middle=hi, starts_at_one=small(s.large, folder, 1),
                phase_shift=9, common_depths=depths, shared_keys=len(common_a),
                distinct_by_limit=[distinct(samples, groups, depths, m) for m in range(hi+1)],
                references=sources, rows_sha256=sha256(text.encode("ascii")).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true", help="enumerate all classes on CUDA")
    parser.add_argument("--cpu-through", type=int, choices=range(LAST+1))
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not args.rebuild and (args.write or args.cpu_through is not None):
        parser.error("--write and --cpu-through require --rebuild")
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        if args.rebuild:
            bound = args.cpu_through if args.cpu_through is not None else -1
            data = [census(folder, w, bound) for w in REFERENCES]
        else:
            data = [chunk+"\n" for chunk in RECORDS.read_text().rstrip("\n").split("\n\n")]
        summary = check_all(data, folder)
        if args.write:
            RECORDS.write_text("\n".join(data))
        else:
            check(RECORDS.read_text() == "\n".join(data), "saved returns differ")
        store(REPORT, summary, args.write)
        print("Replayed", sum(row["sums_twice"] for source in summary["references"]
                              for row in source["counts"]), "two-round return classes.")


if __name__ == "__main__":
    main()
