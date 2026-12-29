"""Count decimal carry records with a first pair that never sums to nine.

A block consists of 53 additions. The C++ enumerator works on explicit
sets of base-19 words. This reader uses independent recursive digit tries
and exact integer bounds for the eigenvalues of the resulting graphs.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import struct
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_laps as laps, decimal_signal as signal  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_entropy.json"
ENGINE = ROOT/"build/native/decimal_entropy"
W = signal.W
H = 2**17
BLOCK = len(W)
COLUMNS = (1, 2, 3, 4)


def rules(depth):
    """Use 0 for an empty trie and 1 for a present leaf.

    At a reading of one, a non-nine first sum lies in 0..8. Complement
    all sums after a change of reading to recover this orientation.
    Trie nodes below the first sum may have any of the 19 children.
    """
    check(depth in COLUMNS, "number of columns")
    rows, sizes = [(), ()], [0, 1]
    intern = {(0,)*19: 0}

    def tree(values):
        values = tuple(values)
        if values not in intern:
            intern[values] = len(rows)
            rows.append(values)
            sizes.append(sum(sizes[z] for z in values))
        return intern[values]

    @lru_cache(maxsize=None)
    def flip(x):
        if x < 2:
            return x
        return tree(flip(y) for y in reversed(rows[x]))

    def merge(x, y):
        if x == y or not y:
            return x
        if not x:
            return y
        return union(x, y) if x < y else union(y, x)

    @lru_cache(maxsize=100000)
    def union(x, y):
        return tree(merge(a, b) for a, b in zip(rows[x], rows[y], strict=True))

    @lru_cache(maxsize=800000)
    def image(node, gate):
        if node < 2:
            return node
        result = [0]*19
        for z, moves in zip(rows[node], laps.choices(gate), strict=True):
            if z:
                for y, right in moves:
                    result[y] = merge(result[y], image(z, right))
        return tree(result)

    def advance(u, d):
        moves = laps.choices((d, d-1, 1))
        same, change = [0]*9, [0]*9
        for q, child in enumerate(u):
            if child:
                for y, right in moves[q]:
                    if y < 9:
                        same[y] = merge(same[y], image(child, right))
                    elif y > 9:
                        b = 18-y
                        change[b] = merge(change[b], flip(image(child, right)))
        return tuple(same) if any(same) else (), tuple(change) if any(change) else ()

    initial = 1
    for _ in range(depth-1):
        initial = tree([initial]*19)
    def release():
        flip.cache_clear()
        union.cache_clear()
        image.cache_clear()
        intern.clear()
        rows.clear()

    return (initial,)*9, advance, release, sizes


def graph(depth):
    start, advance, release, sizes = rules(depth)
    current = {start: 0}
    try:
        for _ in range(8):
            before = current
            for i, g in enumerate(W):
                links, nxt = [], {}

                def target(word):
                    return nxt.setdefault(word, len(nxt)) if word else -1

                for u in current:
                    left, right = advance(u, 10**int(g))
                    links.append((target(left), target(right)))
                mass = sum(sum(sizes[k] for k in u) for u in nxt)
                stable = (i == BLOCK-1 and before.keys() == nxt.keys())
                if stable:
                    # Return to the original vertex names at this phase.
                    ids = [before[v] for v in nxt]+[-1]
                    links = [(ids[a], ids[b]) for a, b in links]
                yield len(nxt), mass, links
                if stable:
                    return
                current = nxt
        raise ValueError("no verified repeated layer")
    finally:
        release()


def serialize(n, mass, layer):
    items = " ".join(f"{a} {b}" for a, b in layer)
    return f"{len(layer)} {n} {mass} {items}\n".encode()


def build(depth, native=False):
    data = iter(subprocess.check_output([str(ENGINE), str(depth)]).splitlines(True)) if native else None
    layers, counts, digest = [], [], sha256()
    size = 1
    for i, (n, mass, layer) in enumerate(graph(depth)):
        check(len(layer) == size and n, "broken graph")
        check(all(-1 <= a < n and -1 <= b < n for a, b in layer), "invalid edge")
        if W[i % BLOCK] == "1":
            check(all(a == -1 for a, _ in layer), "growth without a flip")
        line = serialize(n, mass, layer)
        if data is not None:
            check(next(data, None) == line, f"native graph at row {i}")
        digest.update(line)
        layers.append(layer)
        counts.append(mass)
        size = n
    if data is not None:
        check(next(data, None) is None, "extra native data")
    check(len(layers) % BLOCK == 0 and size == len(layers[-BLOCK]), "missing return")
    return layers, max(counts), digest.hexdigest()


def back(layers, v):
    """Apply the ordered product of rectangular transition matrices."""
    for layer in reversed(layers):
        # Use Python index -1 for the absent edge. Keep the input vector intact.
        v = v+[0]
        v = [v[a]+v[b] for a, b in layer]
    return v


def count(layers, blocks):
    """Count words of readings, omitting the final outgoing reading."""
    check(blocks > 0, "empty count")
    stop = min(len(layers), blocks*BLOCK)
    v = [int(a >= 0 or b >= 0) for a, b in layers[stop-1]]
    v = back(layers[stop-BLOCK:stop-1], v)
    for _ in range(blocks-stop//BLOCK):
        v = back(layers[-BLOCK:], v)
    # Either initial orientation. Subsequent readings select unique edges.
    return 2*back(layers[:stop-BLOCK], v)[0]


def accepts(layers, tape):
    """Test an individual word. Its first bit chooses the orientation."""
    check(tape and len(tape) % BLOCK == 0 and set(tape) <= {"0", "1"}, "bad tape")
    size = len(layers)
    q = 0
    for i, c in enumerate(tape):
        layer = layers[i if i < size else size-BLOCK+i % BLOCK]
        if i+1 == len(tape):
            return max(layer[q]) >= 0
        q = layer[q][int(c != tape[i+1])]
        if q < 0:
            return False
    raise ValueError("missing last bit")


def isolate(g, threshold=H):
    """Separate a simple positive eigenvalue by a change of basis.
    The row estimates themselves use only exact integer arithmetic.
    """
    n = len(g[0])
    check(len(g) == BLOCK, "one block expected")
    v = back(g, back(g, [1]*n))
    w = back(g, v)
    s = max(range(n), key=v.__getitem__)
    check(v[s] > 0 and 3*w[s] > 4*threshold*v[s], "leading disc")
    # Compute all rows at once. There are at most 2^32 paths from a
    # state, so the 64-bit lanes never overflow, even in partial products.
    table = back(g, [1 << (64*i) for i in range(n)])
    unpack = struct.Struct("<"+"Q"*n).unpack

    def row(i):
        return unpack(table[i].to_bytes(8*n, "little"))

    ref = row(s)
    bound = Fraction(0)
    for i in range(n):
        if not v[i]:
            check(not w[i], "edge from a dead row to a live row")
            continue
        delta = sum(abs(x*v[s]-y*v[i])*z for x, y, z in zip(row(i), ref, v, strict=True))
        margin = delta+4*abs(w[s]*v[i]-w[i]*v[s])
        check(margin < threshold*v[i]*v[s], "secondary discs")
        bound = max(bound, Fraction(margin, v[i]*v[s]))
    return dict(dimension=n, live=sum(t != 0 for t in v), pivot=s,
                pivot_sum=str(Fraction(w[s], v[s])), bound=str(bound))


def ln_bounds(r):
    """Rational bounds on ln r from the series for twice atanh."""
    check(1 <= r <= 2, "range")
    z = Fraction(r-1, r+1)
    total = sum(2*z**j/j for j in range(1, 33, 2))
    return total, total+2*z**33/(33*(1-z*z))


def rate(g):
    """Give an enclosing interval in units of 10^-10 bits per block."""
    v = [1]*len(g[0])
    for _ in range(12):
        v = back(g, v)
    w = back(g, v)
    check(all(x > 0 or y == 0 for x, y in zip(v, w, strict=True)), "zero weights")
    ratios = [Fraction(y, x) for x, y in zip(v, w, strict=True) if x]
    a, b = min(ratios), max(ratios)
    e = (a.numerator//a.denominator).bit_length()-1
    u, v = ln_bounds(2)
    lo, hi = e+ln_bounds(a/2**e)[0]/v, e+ln_bounds(b/2**e)[1]/u
    scale = 10**10
    low, high = int(lo*scale), int(hi*scale)+1
    check(high-low == 1, "insufficient precision")
    return dict(scale=scale, lower=low, upper=high)


def inputs():
    data = []
    for item in signal.observed():
        tape = item["history"]
        x = item["start"]
        for _ in range(53):
            x = signal.advance(x)
        start = x
        for i, d in enumerate(signal.D, 53):
            y = signal.advance(x)
            c = int(tape[i])
            check(10**(len(y)-len(x)) == d and
                  signal.gate(x, y, d, 82) == (d*c-1, c), "real gate")
            check(int(x[82])+int(x[-83]) != 9 and int(y[82])+int(y[-83]) != 9,
                  "premature sum of nine")
            x = y
        data.append(dict(key=item["key"], start=start, cut=82, tape=tape[53:]))
    return data


def single_changes():
    """One bit changed from each of two genuine 53-step readings."""
    result = []
    for item, (start, i) in zip(signal.observed(), [(53, 38), (0, 30)], strict=True):
        src = item["history"][start:start+BLOCK]
        dst = src[:i]+str(1-int(src[i]))+src[i+1:]
        result.append(dict(key=item["key"], offset=start, changed=i,
                           original=src, modified=dst))
    return result


def case(k, native=False):
    layers, maximum, fingerprint = build(k, native)
    regular = layers[-BLOCK:]
    digits = [count(layers, m) for m in range(1, 5)]
    examples = signal.observed()
    for ex in examples:
        for t in (0, BLOCK):
            check(accepts(layers, ex["history"][t:t+BLOCK]), "lost single block")
    modified = [accepts(layers, item["modified"]) for item in single_changes()]
    check(modified == [k < 4]*2, "unexpected response to a one-bit change")
    allowed = [[accepts(layers, item["history"]*n) for n in (1, 2, 3)] for item in examples]
    return dict(blocks_to_closure=len(layers)//BLOCK, largest_layer=maximum,
                sha256=fingerprint, counts=digits, tests=allowed, modified=modified,
                separation=isolate(regular), bits=rate(regular))


def evaluate(native=False):
    check(BLOCK == 53 and W.count("0") == 32 and W[-1] == "0", "growth")
    results = {}
    for k in COLUMNS:
        results[str(k)] = data = case(k, native)
        print(k, "columns,", data["counts"][0], "records in one block", flush=True)
    return dict(growth=W, threshold=H, examples=inputs(), changes=single_changes(), columns=results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    store(REPORT, evaluate(args.native), args.write)


if __name__ == "__main__":
    main()
