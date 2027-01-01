"""An integer certificate for a four-logarithm lower bound in base ten.

C++ searches for continuation prices. Python rebuilds the streaming
automata by ordinary column addition and checks the prices by a quotient
of the gap graph. No simulation of random inputs or floating point.
"""
from __future__ import annotations

import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
import lzma
from math import gcd, isqrt
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_seven_pairs as prior  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

ENGINE = prior.ENGINE/"decimal_samples"
REPORT = ROOT/"results/decimal_samples.json"
TABLE = ROOT/"results/decimal_samples.txt.xz"
LEAN = ROOT/"results/decimal_samples_lean.json"
UNIT = 10_000_000
NUM, DEN = 99_999, 10_000  # fourth power of the exponential rate
# Cost upper bounds rounded outwards, in thousandths per block.
PRICES = {"0": 2429, "1": 2059, "00": 4000, "01": 3378, "10": 3278, "11": 3317,
          "000": 6817, "001": 5643, "010": 5590, "100": 5064, "101": 4977,
          "1000": 9372, "1100": 9223}
TRIPLES = {"100", "101", "1000"}
CREDIT = (0, 36, 33, 27, 19, 26, 18, 14, 16, 19, 10, 10, 15, 11, 23, 17, 16, 10, 13)


def columns(word, low=0, high=0):
    """Outputs from opposite ends, both indexed from the outside."""
    d, u = [], []
    for x in word:
        low, digit = divmod(x+low, 10)
        d.append(digit)
    for x in reversed(word):
        high, digit = divmod(x+high, 10)
        u.append(digit)
    return d, u[::-1]


def trim(word, up):
    stops = [i for i, x in enumerate(word) if x != 9]
    if len(stops) < 2:
        return ()
    d, u = columns(word)
    return tuple(d[i]+u[i-up] for i in range(stops[0]+1, stops[-1]+up))


def accepts(word, bits):
    for b in bits:
        word = trim(word, int(b))
    return any(x != 9 for x in word)


def scan(table, word, state=0):
    for x in word:
        if state == -1:
            break
        state = table[state][x]
    return state


def constant_tail(table):
    cap = 1
    for i in range(len(table)):
        for x in (0, 9, 18):
            j, power = i, 0
            while j >= 0 and j != table[j][x]:
                j = table[j][x]
                power += 1
                check(power <= len(table), "repeated digit has a nontrivial cycle")
            cap = max(cap, 1+power)
    return cap


@cache
def output(prev, last, count, x, up):
    """Only the new right stop x is needed to finalize these columns.

    For a flat step, the previous stop fixes the low carry at last.
    On a growing step the output starts at the column after last.
    """
    word = (last,)+(9,)*count+(x,)
    d, u = columns(word, max(0, prev))
    start = int(up or prev < 0)
    return tuple(d[i]+u[i-up] for i in range(start, len(word)-1+up))


def prepend(table, up):
    cap = constant_tail(table)
    todo = []
    index = {}

    def state(key):
        if key not in index:
            index[key] = len(todo)
            todo.append(key)
        return index[key]

    start = state((-1, 9, 0, 0))
    raw = []
    for prev, last, count, suffix in todo:
        row = []
        for q in range(19):
            if q == 9:
                row.append(start if last == 9 else
                           state((prev, last, min(cap, count+1), suffix)))
                continue
            if last == 9:
                row.append(state((-1, q, 0, suffix)))
                continue
            new = scan(table, output(prev, last, count, q, up), suffix)
            carry = -1 if up else int(last > 9)
            row.append(-1 if new < 0 else state((carry, q, 0, new)))
        raw.append(row)

    # Refine live states by increasing look-ahead. The order of first
    # occurrence gives a canonical BFS enumeration after minimization.
    ids = [0]*len(raw)+[-1]
    while True:
        classes = {}
        new = []
        for r in raw:
            key = tuple(ids[v] for v in r)
            new.append(classes.setdefault(key, len(classes)))
        new.append(-1)
        if new == ids:
            return tuple(classes)
        ids = new


@cache
def language(bits):
    if not bits:
        return (tuple(0 if x == 9 else -1 for x in range(19)),)
    return prepend(language(bits[1:]), int(bits[0]))


def components(graph):
    """Iterative Kosaraju, sources first. Record a path offset in each SCC."""
    n = len(graph)
    rev = [[] for _ in graph]
    for i, row in enumerate(graph):
        for j, shift in row:
            rev[j].append((i, shift))
    done = bytearray(n)
    post = []
    for i in range(n):
        todo = [i]
        while todo:
            j = todo.pop()
            if j < 0:
                post.append(~j)
            elif not done[j]:
                done[j] = 1
                todo.append(~j)
                todo.extend(k for k, _ in graph[j] if not done[k])

    comp, delta, count = [-1]*n, [0]*n, 0
    for start in reversed(post):
        if comp[start] >= 0:
            continue
        comp[start] = count
        todo = [start]
        while todo:
            j = todo.pop()
            for i, shift in rev[j]:
                if comp[i] < 0:
                    comp[i] = count
                    delta[i] = (delta[j]-shift) % 18
                    todo.append(i)
        count += 1

    mod = [18]*count
    exits = [set() for _ in mod]
    for i, row in enumerate(graph):
        u = comp[i]
        for j, inc in row:
            v = comp[j]
            shift = (delta[i]+inc-delta[j]) % 18
            if u == v:
                mod[u] = gcd(mod[u], shift)
            else:
                check(u < v, "component order")
                exits[u].add((v, shift))
    return comp, delta, mod, exits


def tag(a, q, h):
    return (q+1-a) % h


class Gap:
    """Build a majorant by induction on the condensation DAG.

    Encode a gap by its length mod 2 and its sum mod 9 as one integer
    mod 18. At node i add delta[i] to the code. Inside an SCC this adjusted
    label cannot change modulo mod[C]. At an exit it changes by 'shift'.
    Only containment is needed; treating extra words as possible is safe.
    """

    def __init__(self, table, h):
        self.table, self.h = table, h
        graph = []
        for row in table:
            for a in range(h):
                graph.append([(j*h+tag(a, q, h), q if q % 2 else (q+9) % 18)
                              for q, j in enumerate(row) if j >= 0])
        self.comp, self.delta, self.mod, edges = components(graph)
        self.arcs = sum(map(len, graph))
        self.targets = []
        for u, row in enumerate(edges):
            self.targets.append([(v, shift % gcd(self.mod[u], self.mod[v]))
                                 for v, shift in row])

    def charges(self, v, q, a):
        # A gap can terminate here precisely when the tag fits. Account
        # for the price after reading q at the right endpoint.
        cost = [[0]*m for m in self.mod]
        h = self.h
        b = tag(a, q, h)
        for j, row in enumerate(self.table):
            if row[q] >= 0:
                i = j*h+a
                u = self.comp[i]
                r = self.delta[i] % self.mod[u]
                cost[u][r] = max(cost[u][r], v[row[q]*h+b])
        for u in reversed(range(len(cost))):
            m = self.mod[u]
            for w, shift in self.targets[u]:
                # Lift the target residue to every compatible source
                # residue. This also covers components with no circuits.
                dest = cost[w]
                g = gcd(m, len(dest))
                if g == 1:
                    z = max(dest)
                    for i in range(m):
                        if cost[u][i] < z:
                            cost[u][i] = z
                else:
                    for i in range(m):
                        for j in range((i-shift) % g, len(dest), g):
                            if cost[u][i] < dest[j]:
                                cost[u][i] = dest[j]
        return [sum(row)*(18//len(row)) for row in cost]

    def pair(self, v, q, a):
        lo = self.charges(v, q, a)
        hi = self.charges(v, 18-q, self.h-1-a)
        total = [UNIT+(x+y+35)//36 for x, y in zip(lo, hi)]
        return [total[u] for u in self.comp]

    def check(self, v):
        check(len(v) == len(self.comp) and min(v) >= UNIT, "invalid vector")
        for q, a in product(range(9), range(self.h)):
            costs = self.pair(v, q, a)
            check(all(x >= y for x, y in zip(v, costs)), "continuation inequality")

    def triple(self, v):
        check(self.h == 1, "unexpected tags in triple")
        values = Counter()
        counts = Counter()
        first = self.table[0]
        for z in range(9):
            after_two = self.pair(v, z, 0)
            for y in range(9):
                after_one = self.pair(after_two, y, 0)
                for x in range(9):
                    key = tuple(sorted((x, y, z)))
                    values[key] += 2*UNIT+after_one[first[x]]+after_one[first[18-x]]
                    counts[key] += 2
        check(len(values) == 165 and sum(counts.values()) == 2*9**3, "not all triples")
        return max((v+counts[k]-1)//counts[k] for k, v in values.items())


# Twice the upper bound on the expected length plus 29/18. These first
# bits can be read directly from iid digit pairs before using any tags.
INITIAL = {"0": 10, "00": 16, "000": 19, "1": 8, "01": 14, "001": 20}


def bootstrap(bits, rounds=32):
    """Try a fresh chunk if the first rounds pairs do not suffice."""
    table = language(bits)
    count = [1]+[0]*(len(table)-1)
    total, scale = 0, 1
    for _ in range(rounds):
        total = (total+sum(count))*100
        scale *= 100
        nxt = [0]*len(table)
        for i, c in enumerate(count):
            for x, j in enumerate(table[i]):
                if j != -1:
                    nxt[j] += (10-abs(x-9))*c
        count = nxt
    wins = scale-sum(count)
    # (sum of survival probabilities) / probability of success
    check(wins > 0 and 18*total <= (9*INITIAL[bits]-29)*wins, "bootstrap cost")
    return (total*UNIT+wins-1)//wins


def leading(s, carry):
    up = int(s+carry >= 10)
    nxt = (s % 10)+1 if up else 2*s+carry
    check(1 <= nxt <= 18, "leading sum")
    return str(up), nxt


def initial():
    costs = {w: bootstrap(w) for w in INITIAL}
    heads = set(range(1, 19))
    for k in range(5):
        # Flat prefix without the first increase, and that prefix followed by one.
        if k:
            a, b = (INITIAL["0"*k], 2) if k <= 3 else (INITIAL["000"]*PRICES["0"], 2000)
            check(a**4 <= (4*b)**4*NUM**k//DEN**k, "flat prefix")
        edges = {leading(j, h) for j in heads for h in (0, 1)}
        if k <= 2:
            a, b = INITIAL["0"*k+"1"], 2
        else:
            a, b = a*PRICES["1"], b*1000
        for bit, j in edges:
            if bit == "1":
                check(a**4*CREDIT[j] <= 4*(4*b)**4*NUM**(k+1)//DEN**(k+1), "first increase")
        heads = {s for u, s in edges if u == "0"}
    check(not heads, "five flat steps")
    return costs


@cache
def partition(bits):
    """Minimum product, with denominator 1000**len(bits)."""
    if not bits:
        return 1
    return min(partition(bits[:-len(w)])*p*1000**(len(w)-1)
               for w, p in PRICES.items() if bits.endswith(w))


def cover():
    """All paths, restarting at the first prefix paying the next credit."""
    stops = Counter()
    internal = 0

    def walk(start, s, bits):
        nonlocal internal
        lhs = partition(bits)**4
        rhs = CREDIT[start]*(NUM*1000**4//DEN)**len(bits)
        if bits and lhs*CREDIT[s] <= rhs:
            stops[len(bits)] += 1
            return
        check(len(bits) < 11, "prefix failed to close")
        check(4*lhs <= rhs, "truncated prefix")
        internal += 1
        for carry in (0, 1):
            bit, nxt = leading(s, carry)
            walk(start, nxt, bits+bit)

    for s in range(1, 19):
        walk(s, s, "")
    check(sum(stops.values()) == 18+internal, "incomplete cover")
    return {"credit_1_to_18": list(CREDIT[1:]), "internal": internal,
            "leaves_by_length": [stops[i] for i in range(1, 12)]}


def failures(digits, steps):
    """The early-palindrome probability is at most 2**(-failures(D,T))."""
    check(digits > 0 and steps >= 0, "range")
    pairs = max(0, digits//2-1)
    if steps > 4*digits.bit_length():
        return 0
    chunk = 1+isqrt(isqrt((32**4*NUM**steps-1)//DEN**steps))
    return pairs//chunk


def read_prices(raw, word):
    parts = raw.split()
    check(len(parts) >= 4 and parts[0].decode() == word, "table header")
    tags, n, top, *v = map(int, parts[1:])
    h = 11 if word.startswith("0") and len(word) > 1 else 1
    table = language(word)
    check(h == tags and n == len(table) and len(v) == h*n, "dimensions")
    game = Gap(table, h)
    game.check(v)
    if word in TRIPLES:
        bound = game.triple(v)
    else:
        bound = UNIT+max(v[table[0][q]*h+a] for q in range(19) if q != 9 for a in range(h))
    check(top == bound and 1000*top <= UNIT*PRICES[word], "block cost")
    return {"states": n, "tags": h, "components": len(game.mod), "arcs": game.arcs,
            "inequalities": n*h*9*h, "iid_triples": word in TRIPLES,
            "verified_units": bound, "cost_thousandths": PRICES[word]}


def report(raw):
    blocks = raw.strip().split(b"\n\n")
    check(len(blocks) == len(PRICES), "wrong block count")
    residues = Counter((i+j) % 9 for i in range(10) for j in range(10) if i != j)
    check(residues == Counter({r: 10 for r in range(9)}), "unequal pair")
    data = {w: read_prices(b, w) for w, b in zip(PRICES, blocks)}
    return {"unit": UNIT, "rate_fourth_power": [NUM, DEN],
            "uncompressed_sha256": sha256(raw).hexdigest(),
            "blocks": data, "inequalities": sum(b["inequalities"] for b in data.values()),
            "bootstrap_pairs_rounded_up_units": initial(), "cover": cover(),
            "tail_examples": [{"digits": d, "steps": t, "negative_exponent": failures(d, t)}
                              for d, t in [(10**6, 12), (10**9, 24), (10**12, 36)]]}


def generate():
    return b"\n".join(subprocess.check_output([ENGINE, word]) for word in PRICES)


MODULES = prior.MODULES[:prior.MODULES.index("GuardFirst")+1]+(
    "MarkerHit", "SampleRow", "SampleMass", "SampleWalls", "SampleTrace", "SampleTag",
    "SampleDual", "SampleOuter", "SampleTree", "SamplePaths", "SampleCover", "SampleInit",
    "SampleSum", "SamplePrice", "Sample",
)
KEYS = ["DecimalSample."+name for name in (
    "actual_schedule", "schedule", "whole_path", "certified", "offered", "head_step",
    "protected_range", "exclude_extension", "witness", "Gate.predict", "genuine", "Gate.span",
    "Gate.confirm", "Gate.copy", "inner", "literal", "excludes", "flux", "transported",
    "injective_gap", "Gate.tags", "label_fit", "encoded", "Runs.dual_run", "Gate.dual_gate",
    "shifted_dual", "uneven", "favorable", "continuation", "price_gap", "iid_three",
)]


def verify(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, KEYS)
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true", help="recompute prices in C++")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--proof", type=Path, help="empty directory for Lean replay")
    args = parser.parse_args()
    raw = generate() if args.rebuild else lzma.decompress(TABLE.read_bytes())
    data = report(raw)
    if args.rebuild and args.write:
        TABLE.write_bytes(lzma.compress(raw))
    else:
        check(raw == lzma.decompress(TABLE.read_bytes()), "different price certificate")
    store(REPORT, data, args.write)
    print("Verified", data["inequalities"], "inequalities and",
          sum(data["cover"]["leaves_by_length"]), "stopping prefixes.", flush=True)
    if args.proof:
        verify(args.write, args.proof)


if __name__ == "__main__":
    main()
