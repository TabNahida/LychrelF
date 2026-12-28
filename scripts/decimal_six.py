"""Earliest positive decimal palindrome for each six-pair sum word.

The native lower-bound checker lists every interval it leaves open.
Close each interval with a finite graph built from whole decimal
blocks. A second native pass checks the integers. --literal repeats
all additions with Python integers, optionally one leading sum at a time.
"""
from __future__ import annotations

import argparse
from collections import Counter
from functools import lru_cache
from itertools import islice, product
import lzma
from math import prod
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_quints as q  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

d, db = q.d, q.d.db
REPORT = ROOT/"results/decimal_six.json"
TABLE = ROOT/"results/decimal_six.txt.xz"
FIRST = 19**5
STOP = 19*FIRST
SLOW = ("GI71IA", "GI7AIA", "GIG1IA", "GIGAIA")


def unpack(j):
    check(FIRST <= j < STOP, "six-pair row outside table")
    out = bytearray(6)
    for i in reversed(range(6)):
        j, out[i] = divmod(j, 19)
    return bytes(out)


def lookup(w):
    p = d.decode(w)
    check(len(p) == 6 and p[0], "expected six sums with positive first sum")
    j = int(w, 19)-FIRST
    with lzma.open(TABLE, "rb") as rows:
        row = next(islice(rows, j, j+1), b"")
    a, t, z = row.decode("ascii").split()
    x, y = d.witness(p, z, int(t))
    return dict(word=w, free=int(a), first=int(t), middle=z, start=x, palindrome=y)


@lru_cache(maxsize=300000)
def histories(p, t):
    """All outer histories with matching ends on this particular step."""
    result = set()
    for letter, dest, pal in q.moves(p):
        tag = bytes([letter])
        if t == 1:
            if pal:
                result.add(tag)
        else:
            result.update(tag+tail for tail in histories(dest, t-1))
    return frozenset(result)


def links(u, final):
    mode, a, c = q.e.letter(u)
    tab = q.paired.local(10, mode, (a, c))
    return tuple(tuple((z, q.e.pack(mode, x, y)) for z, (x, y), h, l in tab.get(s, ())
                       if not final or h == l) for s in range(19))


NEXT = [[links(u, final) for u in range(26)] for final in (False, True)]


def children(w):
    """Strip one initial pair at all times. Build histories from the final
    comparison backwards, using the input sum as the joining index."""
    tails = {s: {b""} for s in range(19)}
    for j in reversed(range(len(w))):
        steps = NEXT[j == len(w)-1][w[j]]
        prev = {}
        for s, outs in enumerate(steps):
            layer = {bytes([u])+v for z, u in outs if z in tails for v in tails[z]}
            if layer:
                prev[s] = layer
        if not prev:
            return []
        tails = prev
    return [(s, v) for s, choices in tails.items() for v in choices]


def close(intervals):
    """A cycle alone cannot accept a finite center. A finite completion
    would reach an empty or single-digit center at a visited vertex."""
    seen = set()
    roots = set()
    edges = attempted = 0
    for w, lo, hi in intervals:
        check(1 <= lo <= hi < 39, "interval")
        for t in range(lo, hi+1):
            attempted += 1
            roots.update(histories(d.decode(w), t))
    histories.cache_clear()
    pending = list(roots)
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        q.no_center(path)
        seen.add(path)
        for _, v in children(path):
            edges += 1
            if v not in seen:
                pending.append(v)
    return dict(intervals=intervals, steps=attempted, roots=len(roots),
                vertices=len(seen), transitions=edges)


def lower(text):
    intervals, depths = [], {}
    last = FIRST-1
    for row in text.splitlines():
        if row.startswith("extra "):
            _, j, lo, hi = row.split()
            check(int(j) > last, "unordered interval")
            last = int(j)
            intervals.append([d.encode(unpack(last)), int(lo), int(hi)])
        else:
            k, n = map(int, row.split())
            check(k not in depths and n >= 0, "depth count")
            depths[k] = n
    check(sorted(depths) == list(range(6, 15)) and sum(depths.values()) == STOP-FIRST,
          "incomplete lower-bound pass")
    return dict(depths=d.counts(depths), graph=close(intervals))


def shortest():
    """Exhaust widths 12 to 18 for the four slowest words. Each profile
    fixes both the first image and the exact number of initial splits."""
    result = []
    for w in SLOW:
        p = d.decode(w)
        best, weight = [], 0
        for m in range(7):
            for tail in product(range(19), repeat=m//2):
                sums = p+bytes(tail)
                for z in "0123456789" if m%2 else "_":
                    x = d.example(sums, z)
                    for _ in range(39):
                        x = str(int(x)+int(x[::-1]))
                    if x == x[::-1]:
                        check(m == 6, "shorter minimizer")
                        best.append(d.encode(bytes(tail))+z)
                        weight += prod(min(v+1, 19-v) for v in sums)
        check(best and "384_" in best, "missing sharp example")
        x, y = d.witness(p, "384_", 39)
        result.append(dict(word=w, width=len(x), completions=best, starts=weight,
                           example=x, palindrome=y))
    return result


def upper(text):
    stats = {tag: {} for tag in ("hit", "gap", "width")}
    cases = {}
    for line in text.splitlines():
        tag, *args = line.split()
        if tag == "example":
            j, a, t, z = args
            p = unpack(int(j))
            w = d.encode(p)
            x, y = d.witness(p, z, int(t))
            check(w not in cases, "duplicated witness")
            cases[w] = dict(free=int(a), first=int(t), middle=z, start=x, palindrome=y)
        else:
            k, value = map(int, args)
            check(tag in stats and k not in stats[tag] and k >= 0 and value > 0, "statistic")
            stats[tag][k] = value
    hits, gaps, widths = (stats[tag] for tag in ("hit", "gap", "width"))
    check(all(sum(v.values()) == STOP-FIRST for v in stats.values()), "wrong size")
    slow = [w for w, row in cases.items() if row["first"] == max(hits)]
    worst = [w for w, row in cases.items() if row["first"]-row["free"] == max(gaps)]
    check(tuple(slow) == SLOW and len(slow) == hits[39] and len(worst) == gaps[31],
          "changed extrema")
    return dict(profiles=STOP-FIRST, histogram=d.counts(hits), improvements=d.counts(gaps),
                widths=d.counts(widths), maximum=max(hits), slowest=slow, largest_gap=worst,
                examples=cases)


def literal(rows, lead=0):
    """Repeat the upper-bound check with ordinary unbounded integers."""
    check(0 <= lead <= 18, "leading sum")
    start, end = (lead*FIRST, (lead+1)*FIRST) if lead else (FIRST, STOP)
    widths = Counter()
    it = islice(rows, start-FIRST, end-FIRST)
    for j, row in zip(range(start, end), it, strict=True):
        a, t, z = row.decode("ascii").split()
        check(1 <= int(a) <= int(t) <= 39, "time")
        x, _ = d.witness(unpack(j), z, int(t))
        widths[len(x)] += 1
    check(sum(widths.values()) == end-start, "missing witnesses")
    if not lead:
        check(not next(rows, None), "extra row")
    return d.counts(widths)


def compare(original, generated):
    """Check every free/true minimum. Permit a different valid completion."""
    changed = 0
    count = 0
    for j, (old,new) in enumerate(zip(original, generated, strict=True), FIRST):
        count += 1
        if old != new:
            a,t,z = new.decode("ascii").split()
            check(old.split()[:2] == [a.encode(),t.encode()], "changed time at "+d.encode(unpack(j)))
            d.witness(unpack(j),z,int(t))
            changed += 1
    check(count == STOP-FIRST, "truncated search")
    return changed


def regenerate(path):
    """Full native search. Alternating files keep disk use below 3 GB
    in addition to the uncompressed table and the cache builder's RAM."""
    tmp = path.parent
    cache = tmp/"distances"
    a, b = tmp/"a", tmp/"b"
    db.run("decimal_delay",6,"prepare",cache)
    db.run("decimal_delay",6,"plan",cache,output=a)
    for depth, stage in ((3,"refine"), (4,"finish")):
        print("CUDA depth",depth,"then",stage,flush=True)
        db.run("cuda_six",depth,source=a,output=b)
        db.run("decimal_delay",6,stage,cache,source=b,output=a)
    with path.open("rb") as old, a.open("rb") as file:
        def rows():
            for j,line in enumerate(file,FIRST):
                name, row = line.split(b" ",1)
                check(len(name) == 6 and int(name,19) == j,"search row order")
                yield row
        n = compare(old,rows())
    print("All times reproduced,",n,"alternative witnesses",flush=True)


def proof(write):
    from scripts import proof_replay as pr
    modules = ("CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary",
               "MiddleDigits", "MiddleFlat", "MiddleGrowth", "MiddleDefect",
               "MiddleBound", "MaximumWord", "MaximumFactor", "MaximumTime",
               "MaximumSplit", "MaximumCross", "GuardColumns", "GuardStep",
               "GuardReference", "GuardTime", "GuardFirst", "GuardCopy",
               "CopyColumns", "RunCertificate", "DecimalDelay", "DecimalWitness",
               "DecimalLocks", "DecimalThirtyNine")
    keys = ["DecimalDelay.ThirtyNine."+n for n in ("seen_six","first","second","third","fourth")]
    keys += ["DecimalDelay.mustReturn","DecimalDelay.mark_correct","DecimalDelay.avoid_correct"]
    with TemporaryDirectory() as tmp:
        report = pr.verify(Path(tmp), modules, keys)
    report["inputs"] = {"formal/"+m+".lean":pr.replay.digest(ROOT/"formal"/(m+".lean"))
                        for m in modules}
    store(ROOT/"results/decimal_six_lean.json", report, write)
    print("Replayed", report["declarations_checked"], "declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lookup", help="six sums, 0..9 and A..I")
    parser.add_argument("--literal", action="store_true", help="repeat literal additions in Python")
    parser.add_argument("--lead", type=int, default=0, help="Python check only for this leading sum")
    parser.add_argument("--search", action="store_true", help="repeat the CPU and CUDA search")
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.lookup:
        check(not (args.write or args.lean or args.lead or args.literal or args.search), "lookup only")
        print(lookup(args.lookup))
        return
    if args.lead:
        check(args.literal and not (args.write or args.lean or args.search), "--lead is only for --literal")
        with lzma.open(TABLE) as rows:
            stats = literal(rows, args.lead)
        print("Leading sum", args.lead, sum(stats.values()), "verified")
        return
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"rows"
        with lzma.open(TABLE) as src, path.open("wb") as out:
            shutil.copyfileobj(src, out)
        upper_report = upper(db.run("audit_decimal_six", "--witnesses", source=path))
        print("Checked", upper_report["profiles"], "integers", flush=True)
        if args.literal:
            with path.open("rb") as rows:
                check(literal(rows) == upper_report["widths"], "literal check")
        bounds = lower(db.run("audit_decimal_six", source=path))
        report = dict(table=db.digest(path), **upper_report, **bounds, shortest=shortest())
        if args.search:
            regenerate(path)
    store(REPORT, report, args.write)
    print("Maximum", report["maximum"], report["slowest"])
    if args.lean:
        proof(args.write)


if __name__ == "__main__":
    main()
