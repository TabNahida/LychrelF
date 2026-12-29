"""Resolve a shared binary expansion in a decimal neutral strip.

The C++ proof uses nested finite horizon graphs. This verifier starts
directly with six columns, keeps the last two in bit sets, traces full
records without trimming and checks the seventh column from each survivor.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import cache
from pathlib import Path
from struct import Struct
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_laps as laps, decimal_signal as signal  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402


LEAN = ROOT/"results/decimal_collision_lean.json"
MODULES = (
    "SignalBound", "SignalBlock", "CodedLychrel", "EndpointGrowth", "DyadicGrowth",
    "Ordinary", "MiddleDigits", "MiddleFlat", "MiddleGrowth", "StripStep",
    "SignalGates", "StripChain", "StripDigits", "SignalOrbit", "CodeCell",
    "CodePack", "CodeConstant", "CodeBound", "CodeReal", "CodeLine", "CodeTour",
    "DecimalCollision",
)
KEYS = tuple("DecimalCoding."+name for name in (
    "reading_test", "integral_test", "error_eq", "difference_bound", "nonpositive",
    "larger", "real_trail", "from_int", "two_blocks", "rejected", "bit_pack",
    "bit_split", "block_step", "base", "binary_range", "assemble", "follows",
    "injective", "flat", "gain", "double", "primitive", "startA", "loopA",
    "startB", "loopB", "wide", "inspect_ok", "make_ok", "one",
))


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


ENGINE = ROOT/"build/native/decimal_collision"
REPORT = ROOT/"results/decimal_collision.json"
GROWTH = signal.W
D = 1 << 32
DEPTH = 6
BLOCKS = 11
REPEAT = 3713813237
HEAD = 626805493
# Six sums, then 53 bits supplied at the inner end in time order.
SEEDS = (
    ((0, 6, 0, 9, 9, 11), 2867555028758669),
    ((7, 18, 4, 15, 5, 11), 159077570719949),
    ((8, 1, 7, 6, 2, 2), 2904835738420485),
    ((8, 9, 3, 12, 7, 0), 2410903761887237),
)


def letters(value):
    """Successive high carries on flats. Zero is a placeholder on gains."""
    check(0 <= value < D, "not a 32-bit word")
    digits = iter(map(int, format(value, "032b")))
    return [next(digits) if d == 1 else 0 for d in signal.D]


def signed(code):
    growth = int(code >= 4)
    code -= 4*growth
    return 10**growth, code//2-1, code % 2


def encode(gate):
    d, a, c = gate
    return 4*(d == 10)+2*(a+1)+c


# Unlike the native search, use the incoming high bits to enumerate a cell.
MOVES = [tuple(tuple((y, encode(h)) for y, h in row) for row in laps.choices(signed(g)))
         for g in range(26)]


@cache
def tiles(g):
    """Images of the 361 two-column inputs, eight mask bits per table."""
    rows = []
    for u in range(19**2):
        i, j = divmod(u, 19)
        v = 0
        for x, b in MOVES[g][i]:
            for y, _ in MOVES[b][j]:
                v |= 1 << (19*x+y)
        rows.append(v)
    out = []
    for i in range(0, 19**2, 8):
        c = [0]
        for v in rows[i:i+8]:
            c.extend([x | v for x in c])
        out.append(c)
    return out


@cache
def heads(q, d):
    """For a non-nine head, each label has at most one successor."""
    check(0 <= q <= 18 and q != 9, "invalid head")
    c = int(q < 9)
    result = {}
    for y, h in laps.choices((d, d*c-1, c))[q]:
        if y != 9:
            bit = -h[1] if d == 1 else 0
            check(bit in (0, 1) and bit not in result, "non-deterministic first sum")
            result[bit] = y, encode(h)
    return result


def inner_sets(width):
    """Intern inner sum vectors by the last two columns and the preceding trie."""
    check(3 <= width <= DEPTH, "inner set dimensions")
    vals = [None]
    ranks = {}
    pack, unpack = Struct("<19I").pack, Struct("<19I").unpack

    @cache
    def leaf(x):
        if not x:
            return 0
        vals.append(x)
        return len(vals)-1

    def node(row):
        if not any(row):
            return 0
        packed = pack(*row)
        k = ranks.setdefault(packed, len(vals))
        if k == len(vals):
            vals.append(packed)
        return k

    root = leaf((1 << 361)-1)
    for _ in range(width-3):
        root = node([root]*19)
    memo, unions = {}, {}

    def merge(a, b):
        if not a or a == b:
            return b
        if not b:
            return a
        r, s = vals[a], vals[b]
        if isinstance(r, int):
            return leaf(r | s)
        key = (a << 32)+b if a < b else (b << 32)+a
        if (out := unions.get(key)) is not None:
            return out
        u = node([merge(i, j) for i, j in zip(unpack(r), unpack(s), strict=True)])
        unions[key] = u
        return u

    def step(u, g):
        key = (u << 5)+g
        if (x := memo.get(key)) is not None:
            return x
        seq = vals[u]
        if isinstance(seq, int):
            out = 0
            rows = tiles(g)
            for i, k in enumerate(seq.to_bytes(46, "little")):
                if k:
                    out |= rows[i][k]
            x = leaf(out)
        else:
            row = [0]*19
            for idx, r in enumerate(unpack(seq)):
                if r:
                    for y, h in MOVES[g][idx]:
                        w = step(r, h)
                        if w:
                            row[y] = merge(row[y], w) if row[y] else w
            x = node(row)
        memo[key] = x
        return x

    def trim():
        if len(memo) > 4800000:
            memo.clear()
        if len(unions) > 2000000:
            unions.clear()

    def release():
        # Recursive closures can keep the larger tables alive until collection.
        leaf.cache_clear()
        for container in (memo, unions, ranks, vals):
            container.clear()
    return root, step, trim, release


def enumerate_pairs(width=DEPTH, blocks=BLOCKS):
    """Every possible unordered initial pair, without pruning by other widths.

    An internal set is a 19-way trie of two-column bit masks. The trie
    uses one integer index per distinct set. Index zero is always empty.
    """
    check(width == DEPTH and 2 <= blocks <= BLOCKS, "strip dimensions")
    root, step, trim, release = inner_sets(width)
    # Keep multiplicities throughout. After two blocks a code retains just
    # the two initial sums and the first two words, so repeats are expected.
    v = {(x, y, root, root): [x*19+y] for x in range(19)
         for y in range(x+1, 19) if x != 9 and y != 9}
    results = []
    for t, d in enumerate(signal.D*blocks):
        w = defaultdict(list)
        for (x, y, r, s), codes in v.items():
            f, h = heads(x, d), heads(y, d)
            for a, (p, g) in f.items():
                if a not in h:
                    continue
                q, b = h[a]
                m = step(r, g)
                if not m:
                    continue
                n = step(s, b)
                if not n:
                    continue
                check(p != q, "merged first sums")
                state = (p, q, m, n) if p < q else (q, p, n, m)
                if t < 106 and d == 1:
                    w[state].extend(2*c+a for c in codes)
                else:
                    w[state].extend(codes)
        v = w
        if (t+1) % 53 == 0:
            results.append([len(v), sum(map(len, v.values()))])
        trim()
    words = {c for row in v.values() for c in row}
    release()
    return results, sorted(list(divmod(q >> 64, 19))+[(q >> 32) % D, q % D] for q in words)


def run(q, inputs):
    """Evaluate one 53-step witness by ordinary carries in both directions."""
    check(len(q) in (DEPTH, 7, 8, 12) and 0 <= inputs < 2**53, "witness dimensions")
    start = q
    word, tape = 0, ""
    for i, d in enumerate(signal.D):
        check(q[0] != 9 and all(0 <= v <= 18 for v in q), "bad sums")
        c = int(q[0] < 9)
        tape += str(c)
        a, b = c, inputs >> (52-i) & 1
        low, high = [], []
        for x in q:
            a, v = divmod(x+a, 10)
            low.append(v)
        for x in reversed(q):
            if len(high) == len(q)-1 and d == 1:
                word = 2*word+b
            b, v = divmod(x+b, 10)
            high.append(v)
        check(b == 1-c, "wrong outgoing high carry")
        high.reverse()
        if d == 10:
            high = [9*c]+high[:-1]
        q = tuple(x+y for x, y in zip(high, low, strict=True))
    check(q[0] != 9, "final nine")
    return dict(start=list(start), inputs=inputs, end=list(q), tape=tape, word=word)


def ceiling(first, n):
    """Direct temporal graph for the member of the pair starting at eight."""
    q, path = 8, []
    for d, bit in list(zip(signal.D*2, letters(first)+letters(REPEAT), strict=True))[:n]:
        y, g = heads(q, d)[bit]
        path.append([(q, y, signed(g))])
        q = y
    sizes = [len(path)]
    for _ in range(5):
        path = laps.lift(path, 0, n)
        check(path is not None, "earlier exclusion")
        sizes.append(sum(map(len, path)))
    check(laps.lift(path, 0, n) is None, "seventh column survived")
    return dict(word=first, input_steps=n, edges=sizes)


def prune_cycle(graph):
    """Trim both ends around time modulo 53. The successor sums may
    differ on every lap. A remaining directed cycle suffices for an
    infinite walk and can have more than 53 edges.
    """
    if graph is None:
        return None
    while True:
        before = sum(map(len, graph))
        good = {q for q, _, _ in graph[0]}
        for i in reversed(range(len(graph))):
            graph[i] = [e for e in graph[i] if e[1] in good]
            good = {q for q, _, _ in graph[i]}
            if not good:
                return None
        good = {y for _, y, _ in graph[-1]}
        for i in range(len(graph)):
            graph[i] = [e for e in graph[i] if e[0] in good]
            good = {y for _, y, _ in graph[i]}
            if not good:
                return None
        if before == sum(map(len, graph)):
            return graph


def periodic_limit(start):
    q, graph = start, []
    for d, bit in zip(signal.D, letters(REPEAT), strict=True):
        y, g = heads(q, d)[bit]
        graph.append([(q, y, signed(g))])
        q = y
    check(q == start, "first column not periodic")
    sizes = [[53, 53]]
    for _ in range(12):
        graph = prune_cycle(laps.lift(graph, 0, 53))
        if not graph:
            return sizes
        sizes.append([sum(len({x for x, _, _ in row}) for row in graph),
                      sum(map(len, graph))])
    raise ValueError("still a periodic extension")

def examples():
    rows = [run(*p) for p in SEEDS]
    for j in (0, 2):
        head, cycle = rows[j:j+2]
        check(head["end"] == cycle["start"] == cycle["end"] and
              (head["word"], cycle["word"]) == (HEAD, REPEAT), "no periodic tail")
    check(rows[0]["tape"] != rows[2]["tape"] and
          rows[1]["tape"] != rows[3]["tape"], "identical readings")
    x = Fraction(REPEAT, D-1)
    y = (HEAD+x)/D
    check(x.denominator == D-1 and x-y == Fraction(23, 32), "wrong points")
    return rows, [str(z) for z in (x, 1-x, y, 1-y)]


def constant(bit):
    """Exclude a tail of all zeros or all ones in the binary expansion."""
    possible = set(range(19))-{9}
    for n, d in enumerate(signal.D*2, 1):
        label = bit if d == 1 else 0
        possible = {heads(q, d)[label][0] for q in possible if label in heads(q, d)}
        if not possible:
            return n
    raise ValueError("constant expansion still possible")


def evaluate(native=False):
    rows, points = examples()
    short = [ceiling(HEAD, 100), ceiling(REPEAT, 52)]
    check(constant(0) == constant(1) == 76, "ambiguous binary expansion")
    wide = run((7, 18, 4, 15, 18, 16, 4, 9, 1, 15, 11, 2), 2274360203689990)
    check(wide["start"] == wide["end"] and wide["tape"] == rows[1]["tape"] and
          wide["word"] == REPEAT, "twelve-column loop")
    limits = [periodic_limit(q) for q in (7, 8)]
    check(list(map(len, limits)) == [12, 6], "wrong maximal widths")
    counts, words = enumerate_pairs()
    expected = [[0, 8, HEAD, REPEAT], [7, 8, REPEAT, REPEAT]]
    expected.extend([[18-b, 18-a, D-1-u, D-1-v] for a, b, u, v in expected])
    check(words == sorted(expected) and counts[-1][1] == 108, "unclassified ambiguity")
    if native:
        lines = subprocess.check_output([str(ENGINE)], text=True).splitlines()
        comparison = [f"paths {counts[-1][1]}"]
        comparison += ["prefix "+" ".join(map(str, row)) for row in words]
        comparison.append(f"empty {max(s['input_steps'] for s in short)}")
        check(lines == comparison, "C++ mismatch")
    return dict(growth=GROWTH, blocks=BLOCKS, columns=DEPTH, constant_stop=constant(0),
                counts=counts, prefixes=words, samples=rows, points=points, exclusions=short,
                twelve=wide, cyclic_sizes=limits)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--native", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    store(REPORT, evaluate(args.native), args.write)
    print("Verified all six-column coincidences and their exclusion in seven columns.", flush=True)
    if args.lean:
        with TemporaryDirectory() as work:
            replay(args.write, Path(work))


if __name__ == "__main__":
    main()
