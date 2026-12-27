"""Count and select binary reverse-addition strips with an alternating low side."""

import argparse
from functools import cache
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import binary_strips as bits, proof_replay, strip_periods as strips  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402
from scripts import binary_patterns as patterns  # noqa: E402

MODULES = (*patterns.MODULES, "BitLoop", "BitLaps", "BitPhased", "BitWalks", "BitTrace",
           "BitEffects", "BitSurvival", "BitRows", "BitTally", "BitDivisors", "BitOrders")
KEYS = ["Ribbon.Binary.Loop."+name for name in (
    "orders", "reduced", "scale", "classify", "single", "exactTally", "formula", "recurrence",
    "evenWords", "evenTest", "evenCriterion", "survives", "code", "table", "oddCard", "traceValue",
    "higher", "trace", "accepted", "unique", "oddLoop", "oddTest", "closes", "located",
)] + ["Ribbon.Binary.Four.locations"]
LEAN = ROOT/"results/binary_loops_lean.json"
REPORT = ROOT/"results/binary_loops.json"
LIMIT = 24


def counts(bound):
    """All high words, then those of least period v. The low phase is fixed."""
    check(bound >= 1, "positive length required")
    a, b, d = [2, 3], [3, 2, 2], [2, 2]
    for _ in range(bound//2):
        a.append(3*a[-1]-a[-2])
        b.append(2*b[-1]-b[-2]+b[-3])
        d.append(2*(d[-1]+d[-2]))
    all_words = [0]
    for v in range(1, bound+1):
        if v % 2:
            all_words.append(3*d[v//3] if v % 3 == 0 else 0)
        else:
            all_words.append(a[v//2]+1-b[v//2])
    least = all_words.copy()
    for v in range(1, bound+1):
        for k in range(2*v, bound+1, v):
            least[k] -= least[v]
        check(0 <= least[v] <= all_words[v], "proper divisors")
    return all_words, least


def count(v):
    """Ordered patterns with least periods 2 and v, including both low phases."""
    return 2*counts(v)[1][v]


def cycles(state):
    """Test recurrence directly in the four carries, without a return-time bound."""
    a, b, odd = state
    for start in range(4):
        p, seen = start, set()
        while p != 4 and p not in seen:
            seen.add(p)
            p = a[p]
            if odd and p != 4:
                p = b[p]
        if p != 4:
            yield start


@cache
def machine():
    """Follow both starting phases, using only local column sums and bits."""
    edges = bits.table()
    def step(t, x, y):
        return tuple(edges.get((x, y, p), 4) for p in t)

    initial = (tuple(range(4)),)*2+(0,)
    states, where, rows = [initial], {initial: 0}, []
    for a, b, i in states:
        row = []
        for y in range(2):
            q = step(a, i, y), step(b, 1-i, y), 1-i
            if q not in where:
                where[q] = len(states)
                states.append(q)
            row.append(where[q])
        rows.append(tuple(row))
    return tuple(states), tuple(rows)


def suffixes(bound):
    """Numbers of accepted suffixes, for each prefix effect."""
    states, rows = machine()
    ways = [tuple(int(bool(tuple(cycles(t)))) for t in states)]
    for _ in range(bound):
        prev = ways[-1]
        ways.append(tuple(prev[a]+prev[b] for a, b in rows))
    return ways


class Index:
    """Lexicographic index on high words. Count distinct digits, regardless of carries."""

    def __init__(self, v, table=None):
        self.half = count(v)//2
        self.v = v
        self.states, self.edges = machine()
        self.ways = suffixes(v) if table is None else table
        check(len(self.ways) > v, "short suffix table")
        # Inclusion/exclusion on the divisor lattice, with the same prefix.
        weights = {}
        for d in reversed(range(1, v+1)):
            if v % d == 0:
                weights[d] = int(d == v)-sum(z for k, z in weights.items() if k % d == 0)
        self.weights = {d: w for d, w in weights.items() if w}
        check(self.under((), [0]) == self.half, "independent count")

    def under(self, prefix, path):
        n = len(prefix)
        result = 0
        for d, weight in self.weights.items():
            if n > d and prefix[d:] != prefix[:-d]:
                continue
            pos = min(d, n)
            result += weight*self.ways[d-pos][path[pos]]
        return result

    def select(self, index):
        check(0 <= index < 2*self.half, "index")
        a, slot = divmod(index, self.half)
        # Normalize the low side by complementing the entire word.
        prefix, path = (), [0]
        for _ in range(self.v):
            row = self.edges[path[-1]]
            before = self.under(prefix+(a,), path+[row[a]])
            check(before >= 0, "prefix count")
            y = a if slot < before else 1-a
            if y != a:
                slot -= before
            prefix += (y,)
            path.append(row[y])
        check(slot == 0 and self.under(prefix, path) == 1, "rank residue")
        state = next(cycles(self.states[path[-1]]))
        return (a, 1-a), tuple(y ^ a for y in prefix), (3-state if a else state)

    def rank(self, x, y):
        check(tuple(x) in ((0, 1), (1, 0)) and len(y) == self.v, "periods")
        a = x[0]
        prefix, path = (), [0]
        result = a*self.half
        for z in y:
            check(z in (0, 1), "nonbinary digit")
            row = self.edges[path[-1]]
            if z:
                result += self.under(prefix+(a,), path+[row[a]])
            prefix += (a ^ z,)
            path.append(row[a ^ z])
        check(self.under(prefix, path) == 1, "not an admissible primitive word")
        return result


def select(v, index):
    return Index(v).select(index)


def verify_cases(ways):
    lengths = (2, 3, 4, 6, 8, 9, 12, 15, 16, 21, 24, 63, 100, 201, 300)
    tested = 0
    for v in lengths:
        ix = Index(v, ways)
        size = 2*ix.half
        indices = range(size) if size <= 140 else sorted({
            0, 1, size//3, size//2-1, size//2, size-2, size-1})
        previous = None
        for i in indices:
            x, y, p = ix.select(i)
            check(ix.rank(x, y) == i and (previous is None or previous < (x, y)), "sorting")
            previous = x, y
            patterns.integer(x, y, p, 8*v+1)
            tested += 1
    return tested


def report(rows):
    all_words, least = counts(300)
    ways = suffixes(300)
    check(all(ways[i][0] == all_words[i] for i in range(1, 301)), "effect graph")
    for v, row in zip(range(1, LIMIT+1), rows, strict=True):
        check(len(row) == 9 and row[:3] == [v, all_words[v], least[v]], "native count")
        for i in (3, 6):
            m, size, first = row[i:i+3]
            if m == -1:
                check(size == first == 0 and i == 6 and least[v] == 2**v-2, "empty peak")
                continue
            check(0 < size <= 2**v and 0 <= first < 2**v, "native peak")
            y = tuple(map(int, format(first, f"0{v}b")))
            if i == 6 and v > 1:
                check(strips.primitive(y), "nonprimitive extremum")
            def test(n):
                return any(strips.trace(2, (0, 1), y, divmod(p, 2), n) for p in range(4))
            check(test(m) and not test(m+1), "finite peak")
    return dict(through=LIMIT, words=2**(LIMIT+1)-2, low=[0, 1],
                columns=["period", "all", "least", "finite_max", "ties", "first",
                         "primitive_finite_max", "primitive_ties", "primitive_first"],
                rows=rows, effects=len(machine()[0]), formula_checks=300,
                integers=verify_cases(ways),
                ordered_counts=[[v, 2*least[v]] for v in (3, 6, 9, 12, 15, 24, 63, 100, 201, 300)])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    p.add_argument("--search", action="store_true")
    p.add_argument("--lean", action="store_true")
    p.add_argument("--native", type=Path, default=ROOT/"build/native")
    args = p.parse_args()
    if args.search:
        text = subprocess.check_output([args.native/"binary_loops", str(LIMIT)], text=True)
        rows = [list(map(int, line.split())) for line in text.splitlines()]
    else:
        rows = json.loads(REPORT.read_text())["rows"]
    result = report(rows)
    store(REPORT, result, args.write)
    print("Verified", result["words"], "words by count and", result["integers"], "integer sums")
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)
        print("Replayed", proof["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
