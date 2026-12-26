"""Decimal repeated ends and palindromes. See docs/decimal-palindrome.md."""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.paired import local  # noqa: E402
from scripts.decimal_depth import LIMIT, census, unpack  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402
from scripts.seven_exterior import native  # noqa: E402

REPORT = ROOT/"results/decimal_palindrome.json"
LEAN = ROOT/"results/decimal_exception_lean.json"
NAMES = ["DecimalException."+name for name in ("join", "reaches", "returns", "sharp")]
DEPTH = 27
FIELDS = ("schedules", "roots", "work", "height", "same", "records")


def parse(data, pg):
    *rows, line = data.splitlines()
    tag, p, g, *values = line.split()
    check(tag == "A" and pg == (int(p), int(g)), "period and growth")
    stats = dict(zip(FIELDS, map(int, values), strict=True))
    check(len(rows) == stats["records"] and rows == sorted(rows), "terminal list")
    return stats, rows


def search(folder, output, workers):
    counts, _ = census(LIMIT)

    def pair(pg):
        p, g = pg
        ((a, left), (b, right)) = [
            parse(native(folder/(pre+"decimal_palindrome"), (), f"{p} {g}\n", output), pg)
            for pre in ("", "audit_")]
        check(left == right, "different terminal records")
        return dict(period=p, growth=g, direct=a, inverse=b), left

    todo = sorted(counts, key=lambda pg: -counts[pg])
    with ThreadPoolExecutor(workers) as pool:
        result = dict(zip(todo, pool.map(pair, todo), strict=True))
    return dict(through=LIMIT, schedules=sum(counts.values()),
                scan=[result[pg][0] for pg in counts],
                terminals=[v for pg in counts for v in result[pg][1]])


def frontiers(r):
    counts, _ = census(LIMIT)
    check(r["through"] == LIMIT and r["schedules"] == sum(counts.values()) == 113398943,
          "coverage")
    parts = Counter()
    depths = Counter()
    terminals = []
    for line in r["terminals"]:
        tag, s, word, high, matched = line.split()
        check(tag == "P" and matched in ("0", "1") and len(high) in (DEPTH, DEPTH+1)
              and high[0] != "0" and high.isascii() and high.isdigit(), "terminal format")
        cut = unpack(s, word)
        pg = len(s), s.count("1")
        check(pg in counts, "unknown period")
        parts[pg] += 1
        depths[len(high)] += 1
        terminals.append((s, cut, high, int(matched)))
    check(depths == {27: 181, 28: 186}, "depth counts")
    for pg, row in zip(counts, r["scan"], strict=True):
        check(pg == (row["period"], row["growth"]), "scan order")
        a, b = row["direct"], row["inverse"]
        for item in (a, b):
            check(item["records"] == parts[pg] and item["schedules"] == counts[pg] and
                  counts[pg] <= item["roots"] <= item["work"] <= 3000000000 and
                  0 <= item["same"] <= item["height"] <= DEPTH+1 and
                  (item["height"] >= DEPTH) == bool(parts[pg]), "phase scan")
        check(a["roots"] == b["roots"] and abs(a["height"]-b["height"]) <= 1 and
              abs(a["same"]-b["same"]) <= 1, "audit")
    return terminals


@lru_cache(maxsize=8192)
def options(bit, old, equal, frontier):
    valid = {}
    for q, row in local(10, "H" if bit == "1" else "O", old).items():
        moves = [(y, v) for y, v, h, l in row if y in frontier and (not equal or h == l)]
        if moves:
            valid[q] = moves
    return valid, frozenset(valid)


def layer(s, cut, mark):
    """Open extension, not requiring any new sum to return in time.

    mark is the time of a palindrome, or None to keep all extensions.
    A marked input needs an even sum, a marked output needs equal digits.
    """
    frontier = frozenset(range(19))
    rows = []
    for i in reversed(range(len(s))):
        valid, frontier = options(s[i], cut[i], mark == i+1, frontier)
        if not valid:
            return
        rows.append(valid)

    path = []

    def extend(i, q):
        if i == 0:
            yield tuple(path)
            return
        for y, v in rows[i-1][q]:
            path.append(v)
            yield from extend(i-1, y)
            path.pop()

    for q in frontier:
        if mark != 0 or q % 2 == 0:
            yield from extend(len(s), q)


def possible(s, cut, mark, n):
    return n == 0 or any(possible(s, u, mark, n-1) for u in layer(s, cut, mark))


def rotate(x, i):
    return x[i:]+x[:i]


def openings(terms):
    """Cut the closed time sequence at every possible initial phase."""
    candidates = []
    for s, cut, h, match in terms:
        p = len(s)
        for j in range(p):
            bits, state = rotate(s, -j), rotate(cut, -j)
            if len(h) == DEPTH+1:
                check(not possible(bits, state, None, 1), "28 pairs could continue")
                continue
            if not j or match:
                candidates.append((bits, state, h, j))
            if j == 0 and match:
                candidates.append((bits, state, h, p))
    profile = []
    for n in range(1, 6):
        candidates = [(s, v, h, j) for s, v, h, j in candidates if possible(s, v, j, n)]
        profile.append(len(candidates))
    check(profile == [493, 16, 7, 3, 2], "open extension counts")
    check(all((len(s), j) == (40, 27) for s, _, _, j in candidates), "palindrome time")
    return profile, candidates


def outer(s, cut, h, mark):
    """A palindromic outer word and the cut determine every word in time."""
    d = len(h)
    top = 10**d
    high, low = h, h[::-1]
    for j in range(len(s)):
        i = (mark+j) % len(s)
        if i == 0:
            pair = high, low
        a, c = cut[i]
        u, rem = divmod(int(high)+int(low[::-1])-a, 10**int(s[i]))
        carry, v = divmod(int(low)+int(high[::-1]), top)
        check(rem == 0 and top//10 <= u < top and carry == c, "outer carry")
        high, low = str(u), str(v).zfill(d)
    check(high == h and low == h[::-1], "outer cycle")
    return pair


def sums(high, low):
    return [int(x)+int(y) for x, y in zip(high, reversed(low), strict=True)]


def no_overlap(q):
    # If d <= length < 2d, part of the sum list describes the same
    # positions twice. The overlapping suffix is symmetric about the center.
    for j in range(len(q)):
        u = q[j:]
        if u == u[::-1] and (len(u) % 2 == 0 or u[len(u)//2] % 2 == 0):
            return False
    return True


def least_and_count(q, first):
    h, l = [], []
    count = 1
    for j, v in enumerate(q):
        a = max(v-9, int(first and not j))
        count *= min(9, v)-a+1
        h.append(str(a))
        l.append(str(v-a))
    return "".join(h), "".join(reversed(l)), count


def iterate(x, steps):
    values = [x]
    for _ in range(steps):
        x = str(int(x)+int(x[::-1]))
        values.append(x)
    return values


def check_middles(s, cut, mark, width):
    """Independent evaluation by linear coefficients of the first sum.

    Only used at the two surviving cuts. Leading zeros in a middle count.
    """
    check(0 < mark < len(s), "expected an interior mark")
    sizes = [width]
    offsets = []
    for bit, (a, c) in zip(s, cut, strict=True):
        offsets.append(a*10**sizes[-1]+c)
        sizes.append(sizes[-1]+int(bit))
    bounds = [10**n for n in sizes[1:]]
    weights = [10**i+10**(width-1-i) for i in range(width//2)]
    choices = [range(19)]*len(weights)
    if width % 2:
        weights.append(10**(width//2))
        choices.append(range(0, 19, 2))
    hits = []
    for sums in product(*choices):
        x = offsets[0]+sum(t*w for t, w in zip(sums, weights))
        if 0 <= x < bounds[0]:
            for i in range(1, len(s)):
                z = int(str(x).zfill(sizes[i])[::-1])
                if i == mark and x != z:
                    break
                x += z+offsets[i]
                if not 0 <= x < bounds[i]:
                    break
            else:
                hits.append(list(sums))
    return hits


def encode(s, cut):
    return "".join(chr(97+2*(a+1 if bit == "1" else -a)+c)
                   for bit, (a, c) in zip(s, cut, strict=True))


def centers(candidates, folder):
    request, expected = [], []
    for s, cut, _, mark in candidates:
        for width in range(11):
            request.append(f"{s} {encode(s, cut)} {mark} {width}\n")
            expected.append(check_middles(s, cut, mark, width))
    if folder is not None:
        text = native(folder/"decimal_middle", (), "".join(request), None)
        for j, (row, hits) in enumerate(zip(text.splitlines(), expected, strict=True)):
            w, k, t, *words = row.split()
            n = j % 11
            actual = [[ord(v)-97 for v in a] if a != "-" else [] for a in words]
            check(int(w) == n and int(k) == 19**(n//2)*10**(n%2)
                  and int(t) == len(words) and actual == hits, "middle census")
    return expected


def conclusions(terms, folder=None):
    profile, pairs = openings(terms)
    evidence = []
    for s, cut, h, t in pairs:
        high, low = outer(s, cut, h, t)
        q = sums(high, low)
        check(no_overlap(q), "overlapping ends possible")
        evidence.append(dict(bits=s, state=encode(s, cut), mark=t, high=high, low=low))
    check(evidence[0] != evidence[1] and all(e["high"] == high and e["low"] == low
                                            for e in evidence), "outer words")
    hits = centers(pairs, folder)
    check(sum(map(len, hits)) == 1 and hits[-2] == [[15, 11, 7, 16, 14]],
          "shortest sum vector")
    mid = hits[-2][0]
    a, b, k = least_and_count(mid[:-1], False)
    m = a + str(mid[-1]//2) + b
    u, v, n = least_and_count(q, True)
    full = high+m+low
    any_pair = u+m+v
    path = iterate(full, len(s))
    check(path[1:] == iterate(any_pair, len(s))[1:] and
          [i for i, x in enumerate(path) if x == x[::-1]] == [t] and
          [len(y)-len(x) for x, y in zip(path, path[1:])] == list(map(int, s)),
          "ordinary orbit or first palindrome")
    z = path[-1]
    check(z.startswith(high) and z.endswith(low) and
          sums(z[:28], z[-28:]) != q+mid[:1] and k == 768 and n*k == 151662868624834560000000,
          "matching ends or counts")
    return dict(open_counts=profile, surviving=evidence, middle_sums=mid, minimum_width=len(full),
                digit_count=k, digit_minimum=full, sum_count=n*k, sum_minimum=any_pair,
                palindrome=path[t], last=z)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--keep", type=Path)
    a = ap.parse_args()
    if a.workers < 1 or a.write and not (a.search or a.lean) or a.keep and not a.lean:
        ap.error("positive workers required, --write needs --search or --lean, --keep needs --lean")
    r = (search(a.bin_dir, a.cache, a.workers) if a.search else json.loads(REPORT.read_text()))
    answer = conclusions(frontiers(r), a.bin_dir if a.search else None)
    if a.search:
        r["conclusion"] = answer
    check(r["conclusion"] == answer, "summary")
    store(REPORT, r, a.write and a.search)
    if a.lean:
        from scripts.block_replay import verify
        modules = [("EndAgreement", None), ("DecimalException", NAMES)]
        with TemporaryDirectory() as tmp:
            report, goals = verify(a.keep or Path(tmp), modules, NAMES, REPORT)
            check(answer["digit_minimum"] in goals and answer["sum_minimum"] in goals,
                  "exported integers")
            store(LEAN, report, a.write)
    print("Verified 28-pair palindrome exclusion and the shortest 27-pair exceptions")


if __name__ == "__main__":
    main()
