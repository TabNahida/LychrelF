"""Check all intermediate palindrome times for shifts in bases through a million."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import one_shift, proof_replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT / "results/shift_visits.json"
LEAN = ROOT / "results/shift_visits_lean.json"
MODULES = (*one_shift.MODULES, "VisitDigits", "VisitChain", "VisitLimit", "VisitCopies",
           "VisitWitnesses")
KEYS = ["Visit.advance", "Visit.appendZero", "Visit.push", "Visit.turn1", "Visit.turn3",
        "Visit.turn4", "Visit.turn5", "Visit.pal", "Visit.double", "Visit.chain",
        "Visit.anyLength", "Visit.zeroCarries", "Visit.aligned", "Visit.liftDigits",
        "Visit.every", "Visit.mirror", "Visit.copies", "Visit.duplicate",
        "Visit.witnesses"]
LIMIT = 1_000_000
START = (1, 0, 0, 0, 1, 0)


def jobs(last):
    return sum(r * (last - max(3, 1 << r) + 1 - int(2 << r <= last))
               for r in range(1, last.bit_length()))


def reverse(b, x):
    z = 0
    while x:
        x, t = divmod(x, b)
        z = b*z + t
    return z


def check_word(b, p, ds):
    """Literal arithmetic without state codes, including the first overflow."""
    check(ds[0] == 1 and all(0 <= d < b for d in ds), "digits")
    x = 0
    for d in ds:
        x = b*x + d
    y, times = x, []
    for j in range(p):
        z = reverse(b, y)
        if z == y:
            times.append(j)
        y += z
        check((y >= b**len(ds)) == (j+1 == p), "overflow")
    check(y == b*x and 0 not in times, "shift or initial palindrome")
    return tuple(times)


def family(j):
    m = 8 << j
    k = 2*m**3 - m*m - 4*m + 2
    a, c, d = 4*m**3 - 9*m, 6*m**3 + m*m - 12*m - 1, 8*m**3 - 14*m
    return m*k+1, [1, 0, k-2, a, c, d, c, a, k-1]


def times(p, mask):
    return tuple(i for i in range(1, p) if mask & (1 << (p-1-i)))


def bitset(p, selected):
    return sum(1 << (p-i-1) for i in selected)


def parse_scan(text, audit=False):
    rows = {}
    lines = text.strip().splitlines()
    for line in lines[:-1]:
        kind, *ds = line.split()
        b, p, i, w, *word = map(int, ds)
        check(kind == ("W" if audit else "S"), "row tag")
        check(3 <= b <= LIMIT and 1 <= i < p <= b.bit_length() and b != 1 << p,
              "job outside range")
        check(w > 0 and (b, p, i) not in rows, "duplicate or invalid hit")
        if audit:
            check(not word, "trailing data")
        else:
            check(len(word) == w and i in check_word(b, p, word), "shortest witness")
        rows[b, p, i] = w
    tag, *nums = lines[-1].split()
    total, hits, visits, *extra = map(int, nums)
    check(tag == "Z" and total == jobs(LIMIT) and hits == len(rows), "range incomplete")
    check(len(extra) == (0 if audit else 1), "range columns")
    return rows, [visits, *extra]


def requests(rows):
    available = defaultdict(set)
    for b, p, i in rows:
        available[b, p].add(i)
    return "".join(f"{b} {p} {i} {bitset(p, available[b, p])}\n"
                   for b, p, i in sorted(rows))


def read_widths(scan, audit, text):
    rows, work = parse_scan(scan)
    other, audit_work = parse_scan(audit, True)
    check(rows == other, "independent range scans disagree")
    blocks, witnesses, counts = {}, {}, {}
    current = None
    for line in text.strip().splitlines():
        kind, *ds = line.split()
        values = list(map(int, ds))
        if kind == "B":
            check(current is None and len(values) == 3, "bad block")
            current = b, p, i = tuple(values)
            check(current in rows and current not in blocks, "unexpected block")
            blocks[current] = set()
            by_time = defaultdict(dict)
        elif kind == "Y":
            mask, w, *word = values
            hit = times(p, mask)
            key = b, p, hit
            check(mask == bitset(p, hit) and i in hit and len(word) == w, "mask")
            check(hit == check_word(b, p, word), "wrong exact schedule")
            check(hit not in blocks[current], "duplicate width witness")
            blocks[current].add(hit)
            if key in witnesses:
                check(len(witnesses[key]) == w, "inconsistent minimum")
            witnesses[key] = min(witnesses.get(key, word), word)
        elif kind == "C":
            mask, w, n = values
            hit = times(p, mask)
            check(i in hit and hit in blocks[current] and mask == bitset(p, hit), "count mask")
            check(n > 0 and w not in by_time[hit], "repeated count")
            by_time[hit][w] = n
        else:
            check(kind == "Z" and values[0] == len(blocks[current]), "incomplete block")
            check(min(len(witnesses[b, p, h]) for h in blocks[current]) == rows[current],
                  "minimum across schedules")
            for hit in blocks[current]:
                key = b, p, hit
                check(counts.setdefault(key, by_time[hit]) == by_time[hit], "count mismatch")
            current = None
    check(current is None and blocks.keys() == rows.keys(), "missing widths")
    for (b, p, hit), ds in witnesses.items():
        check(all(hit in blocks[b, p, i] for i in hit), "missing shared schedule")
    stats = {"backward_states": work[0], "tree_restarts": work[1],
             "forward_states": audit_work[0]}
    data = [{"base": b, "delay": p, "times": list(hit), "digits": witnesses[b, p, hit],
             "counts": [[w, n] for w, n in sorted(counts[b, p, hit].items())]}
            for b, p, hit in sorted(witnesses)]
    return data, stats


def search(native, workers):
    def one(name):
        return subprocess.check_output([native/name, "3", str(LIMIT), str(workers)], text=True)

    with ThreadPoolExecutor(max_workers=2) as pool:
        scan, audit = pool.map(one, ["shift_visits", "audit_shift_visits"])
    rows, _ = parse_scan(scan)
    output = subprocess.run([native/"visit_widths"], input=requests(rows),
                            text=True, check=True, capture_output=True)
    return read_widths(scan, audit, output.stdout)

def reflected(s):
    h, l, a, f, u, v = s
    return l, h, f, a, v, u


def invert(s, b, p, zero):
    """Reverse single additions independently of visit_widths' block equation."""
    h, l, a, f, u, v = s
    for dv in range(2):
        end = l - v + b*dv
        if end < 0 or end+2 > 2*b or not -1 <= end-b*u < b:
            continue
        layer = [(end, 0, 0)]
        for j in range(p-1):
            out, into = (a >> j) & 1, (f >> j) & 1
            new = []
            for total, c, d in layer:
                for right in range(1 + int(not (zero >> j & 1))):
                    old, left = divmod(total+b*(out+right)-into, 2)
                    if (zero >> j & left) or old < 0:
                        continue
                    if (old+left)//b != out or (old+into)//b != right:
                        continue
                    new.append((old, c+(left << j), d+(right << j)))
            layer = new
            if not layer:
                break
        for old, c, d in layer:
            for du in range(2):
                top = end-b*u+du
                if 0 <= top < b and 0 <= old-h < b:
                    yield top, old-h, c, d, du, dv


def check_counts(b, p, i, allowed, expected):
    """Count every path of each small length. If a subset of allowed times
    is missing, also exhaust the reachable graph with a time mask."""
    zero = 1 << (p-1-i)
    required = {bitset(p, hit): dict(a["counts"]) for hit, a in expected.items()}
    bounds = {bitset(p, hit): len(a["digits"]) for hit, a in expected.items()}
    cache = {}
    initial = START, (1 << (p-1))-1
    counts = {m: {} for m in required}
    layer = {initial: 1}
    reach = set()
    pending = len(bounds) < (1 << (len(allowed)-1))
    rounds = max(bounds.values())
    k = 0
    while layer and (k < rounds or pending):
        new = defaultdict(int)
        for key, n in layer.items():
            s, mask = key
            if pending:
                reach.add(key)
            if s not in cache:
                t = reflected(s)
                adj = tuple(invert(s, b, p, zero))
                cache[s] = (t == s, t in adj, [(z, ~(z[2] | z[3])) for z in adj])
            even, odd, arcs = cache[s]
            if even or odd:
                check(mask in required, f"extra schedule in {b} for {i}")
                if k < bounds[mask]:
                    row = counts[mask]
                    if even:
                        row[2*k] = row.get(2*k, 0) + n
                    if odd:
                        row[2*k+1] = row.get(2*k+1, 0) + n
            for z, keep in arcs:
                q = z, mask & keep
                if k+1 < rounds:
                    new[q] += n
                elif pending and q not in reach:
                    new[q] = 1
        k += 1
        layer = new
    check(counts == required, f"path counts at base {b}, time {i}")


def verify(data, stats):
    groups = defaultdict(dict)
    bases = {}
    magnitudes = Counter()
    for item in data:
        b, p, hit = item["base"], item["delay"], tuple(item["times"])
        check(3 <= b <= LIMIT and 1 < p <= b.bit_length(), "range")
        check(bases.setdefault(b, p) == p, "more than one delay in a base")
        check(hit and hit not in groups[b, p], "empty or duplicate schedule")
        ds = item["digits"]
        check(check_word(b, p, ds) == hit, "interior visits")
        check(len(hit) <= p-2, "all interior times")
        for gap in (0, 1, 7):
            check(check_word(b, p, ds+[0]*gap+ds) == hit, "replication")
        widths = [d for d, n in item["counts"] if n > 0]
        check(widths == sorted(set(widths)) and widths[0] == len(ds)
              and widths[-1] < 2*len(ds) and len(widths) == len(item["counts"]), "widths")
        groups[b, p][hit] = item
    for (b, p), schedules in groups.items():
        available = set().union(*schedules)
        for i in available:
            magnitudes[i] += 1
            check_counts(b, p, i, available, {h: a for h, a in schedules.items() if i in h})
    for j in range(33):
        b, ds = family(j)
        check(check_word(b, j+4, ds) == tuple(range(1, j+2)), "nine-digit chain")
    check((len(bases), sum(magnitudes.values()), len(data)) == (65, 73, 69),
          "census totals")
    return {"through": LIMIT, "triples": jobs(LIMIT), "work": stats, "bases": len(bases),
            "successes": sum(magnitudes.values()), "visits": sorted(magnitudes.items()),
            "schedules": len(data), "rows": data}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true")
    parser.add_argument("--native", type=Path, default=ROOT/"build/native")
    parser.add_argument("--workers", type=int, default=3, help="threads per range scan")
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.write and not args.search:
        parser.error("--write requires both range scans (--search)")
    if not 1 <= args.workers <= 32:
        parser.error("--workers must be 1 to 32")
    if args.search:
        data, stats = search(args.native, args.workers)
    else:
        raw = json.loads(REPORT.read_text())
        data, stats = raw["rows"], raw["work"]
    report = verify(data, stats)
    store(REPORT, report, args.write)
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN, proof_replay.verify(Path(tmp), MODULES, KEYS), args.write)
    print(f"{report['triples']} triples, {report['bases']} bases, {len(data)} schedules")


if __name__ == "__main__":
    main()
