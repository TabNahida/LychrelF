"""Uniform five-pair bound and exact finite streaks in Mersenne bases."""
from __future__ import annotations

import argparse
from functools import lru_cache
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.four_pairs import follow  # noqa: E402
from scripts import proof_replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

ROOT = proof_replay.ROOT
MODULES = ("CodedLychrel", "EndpointGrowth", "DyadicGap", "FourLanes", "FourPrefix",
           "FourTail", "FourCount", "FourDigits", "FifthLane", "FifthHead", "FifthFork",
           "FifthTurns", "FifthSwitch", "FifthRoute", "FifthThird", "FifthFourth",
           "FifthStop", "FifthCount", "FifthWalk", "FifthCore", "FifthDigits", "FifthCycle")
KEYS = ["MersenneRate."+s for s in (
    "all_positive", "length_growth", "Cycle.four", "Plate.step", "Walk.finite", "Line.short",
    "noThree", "Path.enter", "Fourth.track", "Span.column", "middle", "noSurge", "Pair.drop",
    "Edge.toThree", "Edge.shape", "Edge.first", "cost")]
LEAN = ROOT/"results/five_pairs_lean.json"
REPORT = ROOT/"results/five_pairs.json"
CASES = [(3, 3, 6), (3, 4, 5), (15, 6, 19), (15, 7, 15), (31, 5, 9)]
CASES += [(2**L-1, 5, 8) for L in range(6, 12)]


def next_digits(b, digits):
    low = high = 0
    for x, y in zip(digits, reversed(digits)):
        low = b*low + x
        high = b*high + y
    out = []
    n = low + high
    while n:
        n, digit = divmod(n, b)
        out.append(digit)
    return out[::-1]


def streak(b, x, bound):
    """Measure whole-digit gaps. Continue after a palindrome."""
    check(b >= 3 and x and x[0] and all(0 <= a < b for a in x), 'canonical start')
    gaps = []
    while len(gaps) < bound:
        t, w, start = 0, len(x), x[0]+x[-1]
        while len(x) == w:
            x = next_digits(b, x)
            t += 1
        if t+(start >= 2) != b.bit_length()+(x[0]+x[-1] >= 2):
            break
        gaps.append(t)
    return gaps


def small_inputs(b, x):
    # Only the first image and the initial outer sum matter.
    left = [max(int(i == 0), s-b+1) for i, s in enumerate(x)]
    right = [s-a for s, a in zip(x, left)]
    yield left+right[::-1]
    if x[-1] % 2 == 0:
        yield left[:-1]+[x[-1]//2]+right[-2::-1]


def columns(b, sums, c):
    """Read the two blocks as integers, independently of the C++ column loops."""
    a = 0
    v = 0
    for x in reversed(sums):
        v = b*v+x
    for x in sums:
        a = b*a+x
    a += c
    B = b**len(sums)
    longer = a >= B
    if longer:
        a //= b
    out = []
    while B > 1:
        B //= b
        out.append(a//B % b + v % b)
        v //= b
    return tuple(out), longer


def verify_table(b, depth, n, data, *, residual=None):
    """A record (x,k) excludes k tight gaps starting at the prefix x."""
    width = b.bit_length()
    extent = 2*b-1
    table = {}
    for line in data:
        d, u, k = map(int, line.split())
        check(0 < d <= depth and 0 < k <= n+1, "record dimensions")
        digits = []
        for _ in range(d):
            u, digit = divmod(u, extent)
            digits.append(digit)
        x = tuple(reversed(digits))
        check(u == 0 and 1 <= x[0] <= 3 and x not in table, "record key")
        table[x] = k

    def blocked(x, k):
        if not k:
            return False
        if x[0] >= 4:
            return True
        return any(table.get(x[:i], n+2) <= k for i in range(1, len(x)+1))

    @lru_cache(maxsize=160000)
    def viable(x, left, k):
        # A first jump to outer sum 1 must come one step earlier.
        # With another tight gap left, the only possible next sums are 1..3.
        if k > 1 and (left, x[0]) not in ends:
            return False
        if len(x) > 2 and not viable(x[:-1], left, k):
            return False
        for c in (0, 1):
            y, rise = columns(b, x, c)
            if rise:
                if left == int(y[0] == 1) and not blocked(y, k-1):
                    return True
            elif left and viable(y, left-1, k):
                return True
        return False

    ends = set()
    for last in range(b-1, 2*b-1):
        if last % b <= 2:
            for h in range(width+1):
                ends.add((h+int(last % b == 0), last >> h))
    for x, k in table.items():
        if len(x) > 1 and blocked(x[:-1], k):
            continue
        check(not viable(x, width-int(x[0] >= 2), k), f"uncovered child at {b}, {x}, {k}")
    viable.cache_clear()
    # Cover each possible start by a negative prefix, also checking all
    # shorter widths directly before the outer pairs are disjoint.
    checked = 0
    todo = [(1,), (2,), (3,)]
    while todo:
        x = todo.pop()
        if x in table:
            continue
        if len(x) == depth and residual is not None:
            residual.append(x)
            continue
        check(len(x) < depth, f"uncovered root {b} {x}")
        for word in small_inputs(b, x):
            check(len(streak(b, word, n+1)) <= n, f"short input {b}, {word}")
            checked += 1
        todo.extend(x+(u,) for u in range(extent))
    return len(table), checked


def check_path(b, x, words, loop=False):
    start = x
    for word in words:
        check(word and set(word) <= {"0", "1"}, "invalid carry string")
        y, gains = follow(b, x, word)
        check(gains == [0]*(len(word)-1)+[1], "intermediate growth")
        check(len(word)+(x[0] >= 2) == b.bit_length()+(y[0] >= 2), "gap budget")
        x = y
    check(not loop or x == start, "open loop")


def shorter_graphs():
    check_path(3, (2, 1), ["00"], True)
    check_path(15, (1, 0, 26, 24, 12), ["01000", "1110", "0000", "1000", "010"], True)
    for L in [*range(5, 135), 256, 512, 1024]:
        b = 2**L-1
        check_path(b, (2, 1, 2*b-7, 2*b-15), ["0"*(L-2)+"10"], True)
    # The three high carries crossing a cut are 0,1,1 in the tail.
    for n in range(64):
        check_path(7, (2, 1, 7, 1, 4, 5, 3, 8)+(6,)*n, ["011"], True)


def witness(b):
    if b == 3:
        return [1, 2, 0, 0, 1, 1, 2, 2]
    if b == 15:
        return [1, 0, 12, 8, 0, 0, 12, 0, 11, 14, 9, 14, 9, 1, 14, 14, 0, 0]
    if b == 31:
        return [1, 0, 19, 0, 24, 0, 0, 27, 30, 28, 1, 30, 20, 30, 2, 0]
    if b == 63:
        return [1, 61, 62, 60, 33, 31, 62, 62, 62, 62, 62, 0]
    return [1, b-2, b-1, b-1, b-38, 0, b-95, 112, b-1, b-1, b-1, b-1, 0]


def certify(native, b, d, n):
    output = subprocess.check_output([native/"five_pairs", str(b), str(d), str(n)], text=True)
    start, carries, *obstruction = output.splitlines()
    x = tuple(map(int, start.split()))
    words = carries.split()
    check(len(x) == d and len(words) == n, "wrong path dimensions")
    check_path(b, x, words)
    size, count = verify_table(b, d, n, obstruction)
    row = dict(base=b, pairs=d, local_maximum=n, start=list(x), incoming=words,
               exclusion_records=size, shorter_words_checked=count)
    if (b, d) not in ((3, 3), (15, 6)):
        digits = witness(b)
        gaps = streak(b, digits, n+1)
        check(len(gaps) == n, "integer witness")
        row.update(integer_maximum=n, digits=digits, gaps=gaps)
    print(f"b={b} d={d} maximum={n}, {size} records checked", flush=True)
    return row


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--native", type=Path, default=ROOT/"build/native")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    if args.write and not (args.search or args.lean):
        ap.error("--write requires --search or --lean")
    shorter_graphs()
    print("Checked smaller-graph cycles", flush=True)
    if args.search:
        store(REPORT, [certify(args.native, *case) for case in CASES], args.write)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)


if __name__ == "__main__":
    main()
