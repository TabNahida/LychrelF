"""Four-step returns from base 100002 onwards and individual larger examples.

The C++ programs search. The digit file alone suffices for the positive
proofs, including an independent interpolation in ordinary base-b digits.
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from hashlib import sha256
import json
import lzma
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import paired_short, paired_seeds  # noqa: E402
from scripts.certify_period_four import digits  # noqa: E402
from scripts.return_seeds import check, fingerprint, step, store  # noqa: E402
from scripts.seven_exterior import native  # noqa: E402

REPORT = ROOT/"results/four_survey.json"
DIGITS = ROOT/"results/four_residues.txt.xz"
LEAN = ROOT/"results/four_survey_lean.json"
FIRST, LAST, CHUNK = 100002, 250001, 2000
EXTRA = [(406898, "0101", "0101", 0, 224187, 15),
         (732086, "0101", "0101", 0, 106789, 24),
         (1828994, "0101", "0101", 0, 30247, 20)]


@dataclass(frozen=True)
class Region:
    first: int
    last: int
    report: Path
    residues: Path
    proofs: Path
    prefix: str
    extra: tuple = ()


ORIGINAL = Region(FIRST, LAST, REPORT, DIGITS, LEAN, "Four", tuple(EXTRA))
EXTENSION = Region(LAST+1, 500001, ROOT/"results/four_extension.json",
                   ROOT/"results/four_extension.txt.xz",
                   ROOT/"results/four_extension_lean.json", "Extension")
MILLION = Region(EXTENSION.last+1, 1000001, ROOT/"results/four_million.json",
                 ROOT/"results/four_million.txt.xz",
                 ROOT/"results/four_million_lean.json", "Million")


def ranges(region=ORIGINAL):
    for lo in range(region.first, region.last+1, CHUNK):
        yield lo, min(lo+CHUNK-1, region.last)


def requests(lo, hi, growth):
    for n in range(lo-1, hi):
        ds = sorted(digits(n, growth))
        if not ds:
            continue
        if growth == 1:
            yield f"{n+1} 0001 {len(ds)} "+" ".join(map(str, ds))+"\n"
        else:
            for d in ds:
                yield f"{n+1} {d}\n"


def one_run(call, lo, hi, g):
    names = (("one_overflow_forward", "one_overflow_reverse")
             if g == 1 else ("four_equal", "audit_four_equal"))
    q = "".join(requests(lo, hi, g))
    first, second = (call(name, q).splitlines() for name in names)
    work1 = work2 = tests = 0
    digest = sha256()
    hits = []
    for req, a, z in zip(q.splitlines(), first, second, strict=True):
        base, *data = req.split()
        b = int(base)
        x, y = a.split(), z.split()
        if g == 1:
            check(x[:2] == y[:2] == [base, "0001"], "single overflow")
            v, e = int(x[2]), int(y[2])
            ds = list(map(int, data[2:]))
            check(int(data[1]) == len(ds) and x[4:] == y[4:], "single distances")
            widths = list(map(int, x[4:]))
        else:
            check(x[:3] == y[:3] and x[:2] == [base, *data] and len(y) == 4,
                  "two-overflow distance")
            v, e = int(x[3]), int(y[3])
            ds, widths = [int(data[0])], [int(x[2])]
            check(len(x) == 4+2*widths[0], "path size")
        check(v >= 0 and e >= 0, "negative work")
        work1 += v
        work2 += e
        for d, w in zip(ds, widths, strict=True):
            check(w >= 0, "incomplete search")
            tests += 1
            digest.update(f"{b} {d} {w}\n".encode())
            if not w:
                continue
            if g == 1:
                line, totals = call("return_search", f"0001 {b} {b} 1 0 2000000\n",
                                    ("interval", str(d))).splitlines()
                x = line.split()
                check(x[:4] == ["H", base, str(d), str(w)] and totals.startswith("R 0001 "),
                      "one-overflow path")
            seed = tuple(map(int, x[4:]))
            hits.append(((b, "0001" if g == 1 else "0101", d, 0, w, 0), seed))
    return dict(tests=tests, hits=len(hits), forward=work1, inverse=work2,
                distance_sha256=digest.hexdigest()), hits


def batch(folder, cache, lo, hi):
    def call(name, request, options=()):
        return native(folder/name, options, request, cache)
    s = f"S 4 {lo} {hi}\n"
    neutral = paired_short.compare(call("paired_short", s), call("audit_paired_short", s),
                                   ranges=[(4, lo, hi)])
    single, hits = one_run(call, lo, hi, 1)
    double, more = one_run(call, lo, hi, 2)
    cases = [(job, None) for job in neutral["neutral_returns"]]
    return dict(first=lo, last=hi, single=single, double=double,
                primary=neutral["primary"][0], audit=neutral["audit"][0]), hits+more+cases


def pieces(folder, cache, workers, region):
    """Submit a bounded window and yield in base order, including slow jobs."""
    with ThreadPoolExecutor(workers) as pool:
        waiting = deque()
        for lo, hi in ranges(region):
            waiting.append(pool.submit(batch, folder, cache, lo, hi))
            if len(waiting) >= workers:
                yield waiting.popleft().result()
        while waiting:
            yield waiting.popleft().result()


def search(folder, cache, workers, region=ORIGINAL):
    batches, found = [], []
    for stats, hits in pieces(folder, cache, workers, region):
        batches.append(stats)
        found.extend(hits)
    found.extend((job, None) for job in region.extra)
    found.sort(key=lambda item: item[0][0])
    return batches, found


def recover(folder, cache, job):
    b, s, c, odd, _, _ = job
    rows = native(folder/"paired_short", (), f"W {b} {s} {c} {odd}\n", cache)
    lines = iter(rows.splitlines())
    seed = paired_seeds.decode(lines, job)
    check(next(lines, None) is None, "extra path")
    return seed


def phases(job, seed):
    b, bits, label, odd, w, radius = job
    check(type(b) is int and b >= FIRST and w > 0 and radius >= 0 and
          len(seed) == 2*(w+radius)+odd and odd in (0, 1), "sizes")
    check(all(type(d) is int and 0 <= d < b for d in seed), "base-b digits")
    if isinstance(label, str):
        check(bits == "0101", "neutral schedule")
        return [(u, a, b-1-a) for u, a in paired_seeds.phases(job, seed)]
    check(bits in ("0001", "0101") and not radius and not odd and
          label in digits(b-1, bits.count("1")), "equal schedule")
    rows, u, a = [], seed, label
    for bit in bits:
        check(u[0] and u[:w] != u[:-w-1:-1], "fixed mismatch")
        rows.append((u, a, a))
        v = step(b, u)
        check(len(v) == len(u)+int(bit), "growth")
        u, a = v, (2*a) % (b-1)
    check(a == label and u == seed[:w]+(a,)*bits.count("1")+seed[w:], "equal return")
    return rows


def expand(row, w, k):
    u, a, c = row
    return u[:w]+(a,)*k+u[w:-w]+(c,)*k+u[-w:]


def certify(job, seed):
    b, bits, label, odd, w, r = job
    rows = phases(job, seed)
    g = bits.count("1")
    # Equal digits with odd growth require a single variable run.
    # Its degree is one. Two variable runs have degree at most two.
    neutral = isinstance(label, str)
    for k in range(1, 3 if neutral else 2):
        for i, row in enumerate(rows):
            if neutral:
                x = expand(row, w, k)
                y = expand(rows[(i+1)%4], w, k + int(i == 3))
            else:
                def insert(t, m):
                    u, a, _ = t
                    return u[:w]+(a,)*m+u[w:]
                x = insert(row, k)
                y = insert(rows[(i+1)%4], k+g*int(i == 3))
            check(step(b, x) == y, "interpolation")
    mismatch = [next(j for j in range(w) if u[j] != u[-j-1]) for u, _, _ in rows]
    return dict(base=b, period=4, growth=g, schedule=bits, width=w, radius=r,
                parity=odd, length=len(seed), seed_sha256=fingerprint(seed),
                mismatch=mismatch, **({"carries": label} if neutral else {"digit": label}))


def job_for(r):
    return (r["base"], r["schedule"], r.get("carries", r.get("digit")),
            r["parity"], r["width"], r["radius"])


def encode(b, seq):
    """Lossless prediction only. The residual may be any digit."""
    before = 0
    for x in seq:
        yield (x+2*before+4) % b
        before = x


def decode(b, seq):
    before = 0
    for x in seq:
        check(0 <= x < b, "residual out of range")
        before = (x-2*before-4) % b
        yield before


def compress(b, seed):
    k = len(seed)//2
    return ",".join(map(str, [*encode(b, seed[:k]), *encode(b, reversed(seed[k:]))]))+"\n"


def restore(b, line):
    v = tuple(map(int, line.split(",")))
    k = len(v)//2
    return (*decode(b, v[:k]), *reversed(tuple(decode(b, v[k:]))))


def read(rows, base=None, path=DIGITS):
    with lzma.open(path, "rt") as inp:
        for i, (r, line) in enumerate(zip(rows, inp, strict=True), 1):
            check(r["line"] == i, "digit index out of order")
            if base in (None, r["base"]):
                yield r, restore(r["base"], line)


def survey(folder, cache, workers, dest=None, region=ORIGINAL):
    batches, rows = [], []

    def ordered():
        for stats, hits in pieces(folder, cache, workers, region):
            batches.append(stats)
            yield from sorted(hits, key=lambda item: item[0][0])
        for job in region.extra:
            yield job, None

    for j, (job, seed) in enumerate(ordered(), 1):
        b = job[0]
        print("Verify", j, b, flush=True)
        if seed is None:
            seed = recover(folder, cache, job)
        rows.append(dict(line=j, **certify(job, seed)))
        if dest is not None:
            line = compress(b, seed)
            check(restore(b, line) == seed, "codec")
            dest.write(line)
    bases = {r["base"] for r in rows}
    return dict(first=region.first, last=region.last, bases=len(bases), odd_bases=sum(b%2 for b in bases),
                digits=sum(r["length"] for r in rows), entries=rows, batches=batches)


def verify(data, region=ORIGINAL):
    check((data["first"], data["last"]) == (region.first, region.last), "domain")
    rows = data["entries"]
    check([r["line"] for r in rows] == list(range(1, len(rows)+1)), "line numbers")
    bases = [r["base"] for r in rows]
    check(bases == sorted(set(bases)) and min(bases) >= region.first and
          [job_for(r) for r in rows if r["base"] > region.last] == list(region.extra), "base list")
    check(data["bases"] == len(rows) and data["odd_bases"] == sum(b%2 for b in bases) and
          data["digits"] == sum(r["length"] for r in rows), "record totals")
    counts = Counter()
    for (a, b), block in zip(ranges(region), data["batches"], strict=True):
        check((block["first"], block["last"]) == (a, b), "coverage")
        within = [r for r in rows if a <= r["base"] <= b]
        for k in ("primary", "audit"):
            t = block[k]
            check((t["period"], t["minimum"], t["maximum"], t["cases"]) ==
                  (4, a, b, 8*(b-a+1)) and t["matches"] == sum("carries" in r for r in within)
                  and t["matches"] <= t["active"] <= t["cases"] and
                  min(t["exterior"], t["center"]) >= 0, "neutral coverage")
        for g, k in enumerate(("single", "double"), 1):
            n = sum(1 for v in range(a-1, b) for _ in digits(v, g))
            t = block[k]
            check(t["tests"] == n and t["hits"] ==
                  sum("digit" in r and r["growth"] == g for r in within)
                  and min(t["forward"], t["inverse"]) > 0 and
                  len(bytes.fromhex(t["distance_sha256"])) == 32, "equal coverage")
            counts[g] += n
    if region in (EXTENSION, MILLION):
        if region == MILLION:
            totals, classes, sizes, shared_base = ((208888, 48888), {1: 3, 2: 59, "paired": 114},
                                                   (176, 12, 86475162), 732086)
        else:
            totals, classes, sizes, shared_base = ((104444, 24444), {1: 7, 2: 39, "paired": 84},
                                                   (130, 10, 25660080), 406898)
        check((counts[1], counts[2]) == totals, "extension equal-digit counts")
        check(Counter("paired" if "carries" in r else r["growth"] for r in rows) == classes,
              "extension four-step classes")
        check((len(rows), data["odd_bases"], data["digits"]) == sizes, "extension size")
        old = json.loads(REPORT.read_text())["entries"]
        shared = [r for r in old if region.first <= r["base"] <= region.last]
        check(len(shared) == 1 and shared[0]["base"] == shared_base and
              any(r == dict(shared[0], line=r["line"]) for r in rows),
              "repeat of the earlier standalone seed")
        return
    check((counts[1], counts[2]) == (62668, 14668), "equal-digit counts")
    check(Counter("paired" if "carries" in r else r["growth"] for r in rows) ==
          {1: 6, 2: 37, "paired": 84}, "four-step classes")
    check(len(rows) == 127 and data["odd_bases"] == 9 and data["digits"] == 14524342,
          "survey size")


def verify_digits(data, base=None, region=ORIGINAL):
    found = False
    for r, seed in read(data["entries"], base, region.residues):
        check(dict(line=r["line"], **certify(job_for(r), seed)) == r, "digit certificate")
        found = True
        if base is not None:
            print(",".join(map(str, seed)))
    check(found, "no matching base")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--workers", type=int, default=3)
    interval = ap.add_mutually_exclusive_group()
    interval.add_argument("--extension", action="store_true", help="use bases 250002 to 500001")
    interval.add_argument("--million", action="store_true", help="use bases 500002 to 1000001")
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--base", type=int)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--keep", type=Path)
    a = ap.parse_args()
    region = MILLION if a.million else EXTENSION if a.extension else ORIGINAL
    if a.workers < 1 or a.keep and not a.lean or a.write and not (a.search or a.lean):
        ap.error("positive workers required, --keep needs --lean, --write needs --search or --lean")
    if a.base is not None and (a.write or a.search or a.lean):
        ap.error("--base only extracts an existing word")
    if a.search and a.write:
        with TemporaryDirectory(dir=ROOT/"results") as tmp:
            path = Path(tmp)/region.residues.name
            with lzma.open(path, "wt", preset=4) as out:
                data = survey(a.bin_dir, a.cache, a.workers, out, region)
            verify(data, region)
            path.replace(region.residues)
    elif a.search:
        data = survey(a.bin_dir, a.cache, a.workers, region=region)
        verify(data, region)
    else:
        data = json.loads(region.report.read_text())
        verify(data, region)
        verify_digits(data, a.base, region)
    if a.base is not None:
        return
    store(region.report, data, a.search and a.write)
    print("Verified four-step constructions in", data["bases"], "bases", flush=True)
    if a.lean:
        from scripts import packed_proofs
        with TemporaryDirectory() as tmp:
            records = packed_proofs.formal(a.keep or Path(tmp), data, a.workers, region)
            store(region.proofs, records, a.write)


if __name__ == "__main__":
    main()
