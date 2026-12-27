"""Count every positive ancestor, grouping by the successive width changes."""
from __future__ import annotations

import argparse
from array import array
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import quinary_earlier as early, quinary_short as short  # noqa: E402
from scripts.return_seeds import check, step, store  # noqa: E402

REPORT = ROOT/"results/quinary_basin.json"
MINIMUM = ROOT/"results/quinary_basin_min.txt"
TIME = 14


def dag(data, width):
    """Count paths and weighted paths. Keep the least input at each node.

    Only the saved sums and the optional center are needed here. Ranks within
    a fixed width compare left digit, child rank and right digit in that order.
    """
    root, n, size = data[:3]
    offsets, arcs = data[3:4+n], data[4+n:4+n+size]
    check(len(arcs) == size and root == n-1 and n >= 2 and offsets[0] == 0
          and offsets[1] == 1 and offsets[-1] == size and arcs[0] == 0, "bad graph")
    count, profiles, odds, depth, rank, choices = ([0]*n for _ in range(6))
    layers = [[] for _ in range(width//2+1)]
    for v in range(1, n):
        left, right = offsets[v], offsets[v+1]
        check(left < right <= size, "bad offset")
        mask = arcs[left]
        if mask:
            check(left+1 == right and (mask < 32 if width % 2 else mask == 32), "bad leaf")
            check(width != 1 or not mask & 1, "zero input")
            count[v] = profiles[v] = mask.bit_count()
            rank[v] = (mask & -mask).bit_length()-1
            continue
        check(left+1 < right, "missing children")
        d = depth[arcs[left+1] >> 4]+1
        check(d <= width//2, "bad depth")
        depth[v] = d
        layers[d].append(v)
        m, prev = width, 0
        for i in range(left+1, right):
            edge = arcs[i]
            child, q = divmod(edge, 16)
            lo = max(q-4, int(v == root))
            mult = min(q, 4)-lo+1
            check(prev < edge and 0 < child < v and depth[child]+1 == d and mult > 0,
                  "inconsistent profile arc")
            prev = edge
            count[v] += mult*count[child]
            profiles[v] += profiles[child]
            m = min(m, (q & 1)+odds[child])
        odds[v] = m
    check(depth[root] == width//2, "wrong root width")
    for layer in layers[1:]:
        keys = []
        for v in layer:
            best = None
            for i in range(offsets[v]+1, offsets[v+1]):
                edge = arcs[i]
                child, q = divmod(edge, 16)
                a = max(q-4, int(v == root))
                key = (a, rank[child], q-a)
                if best is None or key < best:
                    best = key
                    choices[v] = edge
            keys.append(best)
        lookup = {k: i for i, k in enumerate(sorted(set(keys)))}
        for k, v in zip(keys, layer, strict=True):
            rank[v] = lookup[k]
    a, b, v = [], [], root
    while choices[v]:
        c, q = divmod(choices[v], 16)
        x = max(q-4, int(v == root))
        a.append(x)
        b.append(q-x)
        v = c
    minimum = tuple(a+([rank[v]] if width % 2 else [])+b[::-1])
    info = dict(width=width, profiles=profiles[root], count=count[root], min_odd=odds[root],
                nodes=n-1, edges=size-n)
    return info, minimum, data[4+n+size:]


def graph(data):
    """Return (root, offsets, rows) without copying the stream."""
    root, n, size = data[:3]
    return root, data[3:4+n], data[4+n:4+n+size]


def literal(target, g):
    """One-step inverse by ordinary carry arithmetic, independent of the C++ rows."""
    d = len(target)-g
    if d < 1:
        return None
    try:
        sums, center = early.fibers.inverse(target, d)
    except ValueError:
        return None
    if d == 1 and not center[0]:
        return None
    return sums, center


def check_literal(target, g, now):
    expected = literal(target, g)
    check((now is None) == (expected is None), "literal branch")
    if now is None:
        return
    sums, center = expected
    v, offsets, rows = now
    for q in sums:
        check(offsets[v]+2 == offsets[v+1] and rows[offsets[v]+1] % 16 == q, "literal sum")
        v = rows[offsets[v]+1] >> 4
    check(rows[offsets[v]] == 1 << (center[0] if center else 5), "literal center")


def check_layer(later, w, g, now, strip=None):
    """Reconstruct every retained row and every rejection from the output side.

    Choose a split of each known sum, then a low carry. These determine
    the preimage sum and high correction. C++ enumerates in the reverse order.
    Matching rows by their full tuples also checks all branches reported empty.
    """
    if w < 1:
        check(now is None, "zero width")
        return
    root, offsets, rows = later
    if strip is not None:
        outside_a, outside_c, inside_a, inside_c = strip
    else:
        outside_a = outside_c = 0
    result = {}
    if now is not None:
        _, off, raw = now
        result = {tuple(raw[off[v]:off[v+1]]): v for v in range(1, len(off)-1)}
        check(len(result) == len(off)-2, "repeated rows")
    scale = 5**g
    stride = 2*(scale+1)
    moves = {}
    for a in range(-1, scale):
        for c in range(2):
            for s in range(9):
                options = []
                for low in range(5):
                    high = s-low
                    if not 0 <= high < 5:
                        continue
                    for left in range(2):
                        q = low+5*left-c
                        h = q+5*a-scale*high
                        if 0 <= q <= 8 and -1 <= h < scale:
                            options.append((q, h, left, high))
                moves[a, c, s] = options

    dead = 0xffffffff
    memo = array("I", [dead])*(stride*(len(offsets)-1))

    def build(v, a, c, n):
        k = stride*v+2*(1+a)+c
        if memo[k] != dead:
            return memo[k]
        start, end = offsets[v], offsets[v+1]
        suffix = rows[start]
        flags = 0
        arcs = set()
        if strip is not None and n == 0:
            flags = 32 if a == inside_a and c == inside_c and suffix == 32 else 0
        elif n <= 1:
            for d in range(1 if n == 0 else 5):
                z = 2*d+a*5**n+c
                if not 0 <= z < 5**(n+g) or (n == w and (not d or z < 5**(n+g-1))):
                    continue
                if n+g == 2:
                    if any((edge & 15) == z//5+z % 5 for edge in rows[start+1:end]):
                        flags |= 1 << d
                elif suffix & (1 << (z if n+g else 5)):
                    flags |= 1 << (d if n else 5)
        else:
            for j in range(start+1, end):
                child, s = divmod(rows[j], 16)
                for q, h, left, high in moves[a, c, s]:
                    if strip is None and n == w and (not q or not high or (g and high != 1)):
                        continue
                    u = build(child, h, left, n-2)
                    if u:
                        arcs.add(16*u+q)
        key = (flags, *sorted(arcs))
        # The lower-bound strip search may discard an entire new row.
        # The complete ancestry search must account for every nonempty row.
        if strip is not None:
            ans = result.get(key, 0)
        else:
            ans = 0 if key == (0,) else result[key]
        memo[k] = ans
        return ans

    got = build(root, outside_a, outside_c, w)
    check(got == (now[0] if now else 0), "root differs")


def solve(folder, words, *, audit=False):
    """The C++ executable and Python run on the same host (native uint32)."""
    raw = subprocess.check_output([folder/"quinary_entrance", "--basin"],
                                  input="".join(short.text(y)+"\n" for y in words).encode())
    data = memoryview(raw).cast("I")
    answer = []
    for target in words:
        result = {}

        def walk(w, bits, later=None):
            nonlocal data
            for g in (0, 1):
                width, data = data[0], data[1:]
                now = graph(data) if width else None
                if audit:
                    if later is None:
                        check_literal(target, g, now)
                    else:
                        check_layer(later, w-g, g, now)
                if not width:
                    continue
                seq = bits+str(g)
                check(width == w-g, "growth bit mismatch")
                info, small, data = dag(data, width)
                x = small
                for bit in reversed(seq):
                    y = step(5, x)
                    check(len(y)-len(x) == int(bit), "wrong growth")
                    x = y
                check(x == target, "wrong target")
                result[seq] = (info, small)
                walk(width, seq, now)

        walk(len(target), "")
        answer.append(result)
    check(not data, "unread graphs")
    return answer


def digits(n):
    result = []
    while n:
        n, d = divmod(n, 5)
        result.append(d)
    return tuple(reversed(result))


def tiny(folder, cutoff=5):
    """Direct forward enumeration. Positive inputs increase strictly."""
    bound = 5**cutoff
    words = [digits(n) for n in range(1, bound)]
    expected = defaultdict(lambda: defaultdict(list))
    for x in words:
        z, seq = x, ""
        while True:
            y = digits(int(short.text(z), 5)+int(short.text(z[::-1]), 5))
            if len(y) > cutoff:
                break
            seq = str(len(y)-len(z))+seq
            expected[y][seq].append(x)
            z = y
    for y, record in zip(words, solve(folder, words, audit=True), strict=True):
        check(record.keys() == expected[y].keys(), "missing branch")
        for seq, (row, smallest) in record.items():
            xs = expected[y][seq]
            check(smallest == min(xs) and row["count"] == len(xs), "incorrect fiber")
            check(row["profiles"] == len({step(5, x) for x in xs}), "duplicate path")
            odd = min(sum((a+b) % 2 for a, b in zip(x, x[::-1]))//2 for x in xs)
            check(row["min_odd"] == odd, "missed odd sum")
    return len(words)


def record(folder, audit=False):
    seed = tuple(map(int, early.DIGITS.read_text().strip()))
    target = early.advance(seed, TIME)
    branches, = solve(folder, [target], audit=audit)
    counts = Counter()
    maxima = []
    for bits, (row, x) in branches.items():
        check(row["min_odd"] > 0, "possible palindrome")
        counts[row["width"]] += row["count"]
        maxima.append((len(x), x, bits))
    w, smallest, seq = min(maxima)
    check(w == early.WIDTH and smallest <= seed, "changed minimum width")
    check(max(map(len, branches)) == TIME, "changed depth")
    text = short.text(smallest)
    return dict(base=5, steps=TIME, target=short.text(target), branches={k: r for k, (r, _) in
                branches.items()}, proper=sum(counts.values()), including_target=sum(counts.values())+1,
                by_width={str(w): c for w, c in sorted(counts.items())}, minimum_path=seq,
                minimum_sha256=sha256(text.encode()).hexdigest()), text


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--small", action="store_true")
    ap.add_argument("--audit", action="store_true", help="rebuild every inverse layer in Python")
    args = ap.parse_args()
    if args.small:
        print("Compared all", tiny(args.bin_dir), "small targets", flush=True)
    obj, minimum = record(args.bin_dir, args.audit)
    if args.write:
        MINIMUM.write_text(minimum+"\n")
    check(MINIMUM.read_text() == minimum+"\n", "changed minimum")
    store(REPORT, obj, args.write)
    print(len(obj["branches"]), "branches,", len(str(obj["proper"])), "digits in the total")


if __name__ == "__main__":
    main()
