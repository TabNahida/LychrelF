"""Count every decimal shift, check the two tensor orders and audit finite horizons."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
from math import comb
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay, radix_certificate  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT / "results/tenfold.json"
LEAN = ROOT / "results/tenfold_lean.json"
MODULES = (*radix_certificate.MODULES, "TenfoldGraph", "TenfoldSyntax", "TenfoldWords",
           "TenfoldCalc", "TenfoldHalf", "TenfoldCount", "TenfoldRead", "TenfoldProjection")
KEYS = ["Tenfold."+k for k in ("exclude", "Mode.necessary", "Mode.advance1", "Mode.advance2",
        "Mode.inject", "Mode.classify", "step", "census", "atTwoHundred", "atFourHundred",
        "projection")]
WORDS = {1: ("10", "89"), 2: ("1135045", "8864954")}
MIDDLE = ("5729734", "4270265")
SHORT = ((0, 10), (0, 50), (0, 70), (1, 120), (2, 100))
LONG = ((0, 100), (2, 1000), (1, 10000))
COLUMNS = ("packet_cap", "steps", "closed", "subtrees", "depth", "before", "after")


def count(a, n):
    """Budget n for runs followed by a block of cost a, with free final padding."""
    return sum(comb(n-(a-1)*i, i) for i in range(n//a+1))


def amount(d, delay):
    a = len(WORDS[delay][0])
    return count(a, d//2-a)


def half_lists(a, n):
    """Enumerate parameter lists before the middle entry."""
    if n >= 0:
        yield ()
    for g in range(n+1-a):
        for u in half_lists(a, n-a-g):
            yield (g,)+u


def spell(blocks, params):
    h, l = blocks
    return "".join(h+"9"*v+l if i % 2 == 0 else "0"*v for i, v in enumerate(params))


def seeds(d, delay):
    a = len(WORDS[delay][0])
    for u in half_lists(a, d//2-a):
        mid = d-2*(a*(1+len(u))+sum(u))
        params = u+(mid,)+u[::-1]
        x = spell(WORDS[delay], params)
        v = int(x)
        y = v+int(x[::-1])
        if delay == 2:
            check(str(y) == spell(MIDDLE, params), "intermediate digits")
            y += int(str(y)[::-1])
        check(y == 10*v and len(x) == d, "shift")
        yield x


def natural(d, i, delays=(1, 2)):
    """Exact rank at a digit cut after i most significant digits."""
    if not 0 <= i <= d:
        raise ValueError("digit cut")
    s = min(i, d-i)
    total = 0
    for mode in delays:
        a = len(WORDS[mode][0])
        if d < 2*a:
            continue
        if s <= a:
            total += 1
            continue
        j = s-a
        room = d//2-s
        total += count(a, j)
        for r in range(max(1, a-room), min(a, j+1)):
            total += count(a, j-r)
    if i <= 1:
        return min(1, total)
    if i == d:
        return min(1, total)
    return total


def paired(d, i, delays=(1, 2)):
    """Rank after i outside pairs. A possible central digit is read last."""
    m = d//2
    if not 0 <= i <= m:
        raise ValueError("pair cut")
    remaining = m-i
    labels = set()
    for mode in delays:
        a = len(WORDS[mode][0])
        if m < a:
            continue
        if i < a:
            labels.add((mode, "opening"))
            continue
        for v in range(min(2*a, i-a+1)):
            if (-v) % a > remaining:
                continue
            if v % a or remaining >= a:
                labels.add((mode, v))
            elif not remaining and d % 2 == 0:
                labels.add("empty")
            else:
                labels.add("zeros" if v else "nines")
    return min(1, len(labels)) if not i else len(labels)


def support_rank(words, i):
    """Identify independent rows by a triangular minor over every field."""
    rows = defaultdict(set)
    for x in words:
        rows[x[:i]].add(x[i:])
    unique = set(map(frozenset, rows.values()))
    size = len(unique)
    while unique:
        multiplicity = Counter(x for row in unique for x in row)
        unknown = {row for row in unique if all(multiplicity[x] > 1 for x in row)}
        check(len(unknown) < len(unique), "no private coordinate")
        unique = unknown
    return size


def pairs(x):
    m = len(x)//2
    return tuple(zip(x[:m], x[::-1][:m])) + ((x[m],) if len(x) % 2 else ())


def check_cuts(d, targets):
    delays = tuple(targets)
    words = [w for items in targets.values() for w in items]
    check(len(set(words)) == len(words), "collision")
    for i in range(d+1):
        check(support_rank(words, i) == natural(d, i, delays), f"ordinary cut {d}/{i}")
    folded = list(map(pairs, words))
    for i in range(d//2+1):
        check(support_rank(folded, i) == paired(d, i, delays), f"outside cut {d}/{i}")


def verify_ranks():
    markers = []
    for h, l in WORDS.values():
        markers.extend(zip(h, l[::-1]))
        markers.extend(zip(l, h[::-1]))
    check(len(set(markers+list(zip("09", "09")))) == 20, "pair labels")
    for a in (2, 7):
        for n in range(400):
            expected = 1 if n < a else count(a, n-1)+count(a, n-a)
            check(count(a, n) == expected, "count recurrence")
    for d in range(1, 71):
        modes = (1, 2) if d <= 29 else (2,)
        group = {p: list(seeds(d, p)) for p in modes}
        for p in modes:
            check(len(group[p]) == amount(d, p), "cardinality")
            check_cuts(d, {p: group[p]})
        if len(group) > 1:
            check_cuts(d, group)
    first = next(d for d in range(4, 60) if max(paired(d, i) for i in range(d//2+1)) == 18)
    check(first == 52 and paired(52, 20) == 18, "first full paired rank")
    return [dict(width=d, one=amount(d, 1), two=amount(d, 2),
                 natural_middle=natural(d, d//2),
                 paired_max=max(paired(d, i) for i in range(d//2+1)))
            for d in (4, 14, 28, 50, 51, 52, 53, 100, 200, 400, 1000)]


def separated(left, right, steps):
    """Test exterior digits only. Right is read from the least significant end."""
    for t in range(steps+1):
        if left == right:
            return False
        if t == steps:
            return True
        n = len(left)
        h = int(left)+int(right)
        a, b = str(h), str(h+1)
        if len(a) != len(b):
            return False
        common = next((i for i in range(n) if a[i] != b[i]), n)
        lo = int(left[::-1])+int(right[::-1])
        left, right = a[:common], str(lo).zfill(n)[::-1][:common]


def small(cap, steps):
    """Independent Python check on short horizons with ordinary integers."""
    h, l = WORDS[2]
    work = [(h, l[::-1], 1)]
    depth = closed = trees = before = after = 0
    while work:
        left, right, n = work.pop()
        d = len(left)
        depth = max(depth, d)
        if separated(left, right, steps):
            trees += 1
            continue
        check(d <= steps*4+64, "unsettled branch")
        z = "9" if n % 2 else "0"
        for c in ("", z):
            word = left+c+right[::-1]
            before += len(word)
            for _ in range(steps):
                check(word != word[::-1], "palindromic term")
                word = str(int(word)+int(word[::-1]))
            check(word != word[::-1], "palindromic final term")
            after += len(word)
            closed += 1
        work.append((left+z, right+z, n))
        if not cap or n < cap:
            a, b = (l, h) if n % 2 else (h, l)
            work.append((left+a, right+b[::-1], n+1))
    return [cap, steps, closed, trees, depth, before, after]


def native(path, workers):
    return [[int(s) for s in subprocess.check_output(
        [path, str(cap), str(t), str(workers)], text=True).split()] for cap, t in SHORT+LONG]


def verify(rows):
    check(len(rows) == len(SHORT+LONG), "coverage")
    for job, row in zip(SHORT+LONG, rows):
        cap, t, closed, trees, depth, before, after = row
        check((cap, t) == job and closed % 2 == 0, "wrong search")
        check(0 < trees <= closed//2+1 and 7 <= depth <= 4*t+71, "tree size")
        check(14*closed <= before <= after <= before+t*closed, "width change")
        if cap == 0:
            check(2*trees == closed+2, "binary tree")
        if cap == 1:
            check(trees == 1 and depth == 7+closed//2, "single run")
        if job in SHORT and job != (0, 70):
            check(small(*job) == row, "Python window replay")
    return {"ranks": verify_ranks(), "avoidance": [dict(zip(COLUMNS, row)) for row in rows]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--search", action="store_true", help="repeat both native scans")
    parser.add_argument("--bin", type=Path, default=ROOT/"build/native")
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.write and not args.search:
        parser.error("writing results requires --search")
    if not 1 <= args.workers <= 64:
        parser.error("expected between 1 and 64 workers")
    if args.search:
        rows = native(args.bin/"tenfold_steps", args.workers)
        check(rows == native(args.bin/"audit_tenfold_steps", args.workers), "independent scans")
    else:
        cached = json.loads(REPORT.read_text())["avoidance"]
        rows = [[row[key] for key in COLUMNS] for row in cached]
    store(REPORT, verify(rows), args.write)
    print("Checked counts, cut ranks and four short horizons")
    if args.search:
        print("Both full scans agree on all three unbounded-width families")
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN, proof_replay.verify(Path(tmp), MODULES, KEYS), args.write)
        print("Replayed classification, exact counts and recovery from either half")


if __name__ == "__main__":
    main()
