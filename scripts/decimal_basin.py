"""All ancestors of the common nine-round decimal target.

The native solver streams a graph of opposite sums for each possible width
history. Rebuild the graphs independently and replay the least integer in
every layer. The two tests for an initial palindrome are reported separately.
"""
from __future__ import annotations

import argparse
from array import array
from collections import Counter, defaultdict
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_bounds as db, decimal_fixed as fixed  # noqa: E402
from scripts import decimal_orbit as orbit  # noqa: E402
from scripts.return_seeds import check, step, store  # noqa: E402

REPORT = ROOT/"results/decimal_basin.json"
HORIZON = 1_000_000


def word(seq):
    return "".join(map(str, seq))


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
    pals = [0]*n
    layers = [[] for _ in range(width//2+1)]
    for v in range(1, n):
        left, right = offsets[v], offsets[v+1]
        check(left < right <= size, "bad offset")
        mask = arcs[left]
        if mask:
            check(left+1 == right and (mask < 1024 if width % 2 else mask == 1024), "bad leaf")
            check(width != 1 or not mask & 1, "zero input")
            count[v] = profiles[v] = pals[v] = mask.bit_count()
            rank[v] = (mask & -mask).bit_length()-1
            continue
        check(left+1 < right, "missing children")
        d = depth[arcs[left+1] >> 5]+1
        check(d <= width//2, "bad depth")
        depth[v] = d
        layers[d].append(v)
        m, prev = width, 0
        for i in range(left+1, right):
            edge = arcs[i]
            child, q = divmod(edge, 32)
            lo = max(q-9, int(v == root))
            mult = min(q, 9)-lo+1
            check(prev < edge and 0 < child < v and depth[child]+1 == d and mult > 0,
                  "inconsistent profile arc")
            prev = edge
            count[v] += mult*count[child]
            profiles[v] += profiles[child]
            if q%2 == 0:
                pals[v] += pals[child]
            m = min(m, (q & 1)+odds[child])
        odds[v] = m
    check(depth[root] == width//2, "wrong root width")
    for layer in layers[1:]:
        keys = []
        for v in layer:
            best = None
            for i in range(offsets[v]+1, offsets[v+1]):
                edge = arcs[i]
                child, q = divmod(edge, 32)
                a = max(q-9, int(v == root))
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
        c, q = divmod(choices[v], 32)
        x = max(q-9, int(v == root))
        a.append(x)
        b.append(q-x)
        v = c
    minimum = tuple(a+([rank[v]] if width % 2 else [])+b[::-1])
    info = dict(width=width, profiles=profiles[root], count=count[root], min_odd=odds[root],
                palindromes=pals[root], nodes=n-1, edges=size-n)

    def each(node):
        left, right = offsets[node], offsets[node+1]
        mask = arcs[left]
        if mask:
            for x in range(11):
                if mask & (1 << x):
                    yield () if x == 10 else (x,)
        for edge in arcs[left+1:right]:
            child, q = divmod(edge, 32)
            if not q%2 and pals[child]:
                a = (q//2,)
                for center in each(child):
                    yield a + center + a

    check(pals[root] <= 1000, "explicit palindrome list too large")
    pal = sorted(each(root))
    check(len(set(pal)) == len(pal) == pals[root], "palindrome count")
    return info, minimum, pal, data[4+n+size:]


def graph(data):
    """Return (root, offsets, rows) without copying the stream."""
    root, n, size = data[:3]
    return root, data[3:4+n], data[4+n:4+n+size]


def check_literal(target, w, now):
    """Resolve a literal output via integer subtraction, without propagating carries."""
    if not w:
        check(now is None, "zero width")
        return
    v = int(word(target))
    path = []
    n = w
    while n >= 2:
        scale = 10**(n-1) + 1
        opts = []
        for q in range(v%10, 19, 10):
            rest, rem = divmod(v - scale*q, 10)
            if not rem and 0 <= rest <= 2*(10**(n-2)-1) and (n < w or q):
                opts.append((q, rest))
        if not opts:
            check(now is None, "impossible literal profile")
            return
        (q, v), = opts
        path.append(q)
        n -= 2
    if v%2 or v >= 2*10**n or (w == 1 and v == 0):
        check(now is None, "invalid literal center")
        return
    check(now is not None, "missing literal profile")
    i, off, raw = now
    for q in path:
        flag, edge = raw[off[i]:off[i+1]]
        i, digit = divmod(edge, 32)
        check(not flag and q == digit, "wrong literal profile")
    mask, = raw[off[i]:off[i+1]]
    check(mask == 1 << (v//2 if n else 10), "wrong literal center")


def check_layer(later, w, g, now):
    """Reconstruct every retained row and every rejection from the output side.

    Choose a split of each known sum, then a low carry. These determine
    the preimage sum and high correction. C++ enumerates in the reverse order.
    Matching rows by their full tuples also checks all branches reported empty.
    """
    if w < 1:
        check(now is None, "zero width")
        return
    root, offsets, rows = later
    result = {}
    if now is not None:
        _, off, raw = now
        result = {tuple(raw[off[v]:off[v+1]]): v for v in range(1, len(off)-1)}
        check(len(result) == len(off)-2, "repeated rows")
    scale = 10**g
    stride = 2*(scale+1)
    moves = {}
    for a in range(-1, scale):
        for c in range(2):
            for s in range(19):
                options = []
                for low in range(10):
                    high = s-low
                    if not 0 <= high < 10:
                        continue
                    for left in range(2):
                        q = low+10*left-c
                        h = q+10*a-scale*high
                        if 0 <= q <= 18 and -1 <= h < scale:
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
        if n <= 1:
            for d in range(1 if n == 0 else 10):
                z = 2*d+a*10**n+c
                if not 0 <= z < 10**(n+g) or (n == w and (not d or z < 10**(n+g-1))):
                    continue
                if n+g == 2:
                    if any((edge & 31) == z//10+z % 10 for edge in rows[start+1:end]):
                        flags |= 1 << d
                elif suffix & (1 << (z if n+g else 10)):
                    flags |= 1 << (d if n else 10)
        else:
            for j in range(start+1, end):
                child, s = divmod(rows[j], 32)
                for q, h, left, high in moves[a, c, s]:
                    if n == w and (not q or not high or (g and high != 1)):
                        continue
                    u = build(child, h, left, n-2)
                    if u:
                        arcs.add(32*u+q)
        key = (flags, *sorted(arcs))
        ans = 0 if key == (0,) else result[key]
        memo[k] = ans
        return ans

    got = build(root, 0, 0, w)
    check(got == (now[0] if now else 0), "root differs")


def solve(words, through=None):
    """C++ and Python share the host's native unsigned 32-bit format."""
    payload = "".join(word(y)+"\n" for y in words).encode("ascii")
    args = [] if through is None else ["--through", str(through)]
    raw = subprocess.check_output([db.ENGINE/"decimal_basin", *args], input=payload)
    data = memoryview(raw).cast("I")
    answer = []
    for target in words:
        result = {}

        def walk(w, bits, later=None):
            nonlocal data
            if len(bits) == through:
                return
            for g in (0, 1):
                width, data = data[0], data[1:]
                now = graph(data) if width else None
                if later is None:
                    check_literal(target, w-g, now)
                else:
                    check_layer(later, w-g, g, now)
                if not width:
                    continue
                seq = bits+str(g)
                check(width == w-g, "growth bit mismatch")
                info, small, pal, data = dag(data, width)
                for x in [small]+pal:
                    check(x[0] and len(x) == width, "noncanonical input")
                    for bit in reversed(seq):
                        y = step(10, x)
                        check(len(y)-len(x) == int(bit), "wrong growth")
                        x = y
                    check(x == target, "wrong target")
                result[seq] = (info, small, pal)
                walk(width, seq, now)

        walk(len(target), "")
        answer.append(result)
    check(not data, "unread graphs")
    return answer


def ancestry(z):
    table, = solve([tuple(map(int, z))])
    histories = list(table)
    full = histories[-1]
    check(histories == [full[:i] for i in range(1, len(full)+1)], "unexpected branch")
    counts = Counter()
    layers = []
    for bits, (info, small, _) in table.items():
        for key in ("profiles", "count", "palindromes"):
            counts[key] += info[key]
        layers.append(dict(info, steps=len(bits), minimum=word(small)))

    depth, = [len(bits) for bits, (_, _, pal) in table.items() if pal]
    pal = table[full[:depth]][2]
    check(all(x[::-1] == x for x in pal), "non-palindrome")
    earlier = solve(pal)
    excluded = Counter()
    for group in earlier:
        for history, (info, _, _) in group.items():
            steps = depth+len(history)
            check(full[:depth]+history == full[:steps] and not info["palindromes"],
                  "forbidden histories overlap")
            excluded[steps] += info["count"]
    for row in layers:
        hits = excluded[row["steps"]]
        row["through_palindrome"] = hits
        check(row["count"] >= hits+row["palindromes"], "wrong number of rejected ancestors")
    total = counts["count"] - excluded.total()
    least = min((x for _, x, _ in table.values()), key=lambda x: (len(x), x))
    check(all(a["width"] > len(least) for a in layers if
              a["through_palindrome"] or a["palindromes"]), "minimum needs a separate test")
    return dict(growth_backwards=full, layers=layers, **counts, minimum=word(least),
                palindromes_at=depth, words=list(map(word, pal)), earlier=excluded.total(),
                positive=total, strict=total-len(pal))


def groups(ex, report):
    row, = [v for v in report["minima"] if v["rounds"] == 9]
    check(row["gap"] == 18, "different nine-round gap")
    by_time = defaultdict(list)
    for d, tag, code in row["literal_minimizers"]:
        x, literal, mass = fixed.replay(ex, (18, tag, code, 9))
        check(d == ex.data[tag][0] == 72 and literal == 9, "literal nine-round minimum")
        phase = fixed.t.halves.phase(x)
        check(phase in (4, 5, 6), "phase of merger")
        by_time[9-phase].append((x, mass))
    check(sorted(by_time) == [3, 4, 5], "missing entrance time")
    return by_time


def merge(ex, report):
    by_time = groups(ex, report)
    info, targets = [], set()
    for steps, starts in sorted(by_time.items()):
        paths = [fixed.t.halves.images(x, steps) for x, _ in starts]
        counts = [len(set(col)) for col in zip(*paths, strict=True)]
        check(counts[1] == len(starts) and counts[-1] == 1 and counts[-2] > 1,
              "merge time or profile multiplicity")
        targets.add(paths[0][-1])
        for path in paths:
            check(all(x != x[::-1] for x in path), "palindrome before merger")
        info.append(dict(steps=steps, phase=9-steps, profiles=len(starts),
                         starts=sum(w for _, w in starts), distinct=counts[1:]))
    z, = targets
    # Three phase rotations. Further groups of nine pairs insert complete
    # blocks. The Lean certificate uses these same common middle words.
    pad = fixed.t.halves.pad
    y = z
    for j in range(3):
        for steps, starts in by_time.items():
            for x, _ in starts:
                for _ in range(j):
                    x = pad(x)
                check(fixed.t.halves.images(x, steps)[-1] == y, "rotated merger")
        y = pad(y)
    return dict(target=z, profiles=sum(row["profiles"] for row in info),
                starts=sum(row["starts"] for row in info), by_time=info)


def forward(seed, text, n):
    """Compare every field, including the first unequal pair in each term."""
    growth, hits, mismatch, first, last = text.splitlines()
    check(growth.startswith("growth ") and hits == "hits" and mismatch.startswith("mismatch ")
          and first.startswith("first ") and last.startswith("last "), "trajectory headers")
    growth, first, last = growth[7:], first[6:], last[5:]
    check(len(growth) == n and set(growth) <= set("01") and
          len(first) == n+1 and set(first) <= set(orbit.ALPHABET), "trajectory length")
    check(len(last) == len(seed)+growth.count("1") and last.isascii() and last.isdigit()
          and last[0] != "0" and last != last[::-1], "last term")
    counts = Counter(first)
    histogram = [int(z) for z in mismatch.split()[1:]]
    check(histogram and histogram[-1] > 0 and sum(histogram) == n+1 and
          histogram == [counts[orbit.encode(j)] for j in range(len(histogram))], "mismatches")
    idx = next(j for j, (a, b) in enumerate(zip(last, reversed(last))) if a != b)
    check(orbit.encode(idx) == first[-1], "final mismatch")
    initial = min(n, 1000)
    a, b, _, c, _ = orbit.direct(seed, initial).splitlines()
    check(b == hits and a[7:] == growth[:initial] and c[6:] == first[:initial+1],
          "initial orbit by whole integers")
    return dict(steps=n, last_digits=len(last), mismatches=histogram,
                sha256=orbit.digest(text), last_sha256=orbit.digest(last))


def trajectory(z, n, cuda):
    text = db.run("decimal_orbit", z, n)
    if cuda:
        check(db.run("cuda_orbit", z, n) == text, "CPU / CUDA mismatch")
    return forward(z, text, n)


def verify(cuda=False):
    report = json.loads(fixed.REPORT.read_text())
    merger = merge(fixed.t.Exterior(), report)
    z = merger["target"]
    basin = ancestry(z)
    check(len(z) == 163 and len(basin["growth_backwards"]) == 21, "target or ancestry depth")
    return dict(merge=merger, ancestors=basin, forward=trajectory(z, HORIZON, cuda))


def programs(data):
    """At 61 pairs the fixed-width middle never needs more than 64 digits."""
    lines = ["import DecimalMerge", "", "-- Generated by scripts/decimal_basin.py.",
             "namespace DecimalMerge", "open EndPattern DecimalTracking DecimalLifetime",
             "set_option maxHeartbeats 80000000", "set_option maxRecDepth 16384", ""]
    report = json.loads(fixed.REPORT.read_text())
    entries = groups(fixed.t.Exterior(), report)
    pad, phase = fixed.t.halves.pad, fixed.t.halves.phase
    numbers = fixed.dl.numeral_list
    keys = []
    y = data["merge"]["target"]
    for j in range(3):
        d = 72+3*j
        z = y[61:-61]
        q = phase(y)
        lines.append(f"def middle{q} : Coded.Word 10 := {numbers(z)}")
        for n, group in sorted(entries.items()):
            starts = []
            for x, _ in group:
                for _ in range(j):
                    x = pad(x)
                starts.append(x)
            s = starts[0]
            p = phase(s)
            a, b = s[61:d], s[-d:-61]
            pairs = []
            for x in starts:
                path = fixed.t.halves.images(x, n)
                check(x[:d] == s[:d] and x[-d:] == s[-d:] and path[-1] == y, "merger")
                values = [int(v[61:-61]) for v in path[1:-1]]
                total = fixed.batch.total(x[d:-d])
                pairs.append(f"({total},{numbers(values)})")
                for t, v in enumerate(path):
                    h, u, l, w = fixed.t.halves.frames()[(p+t)%12]
                    check(v[:61] == h+3*u and v[-61:] == 3*l+w, "merger frame")
            name = f"join{d}_{n}"
            lines += [f"def set{name} : List (Nat × List Nat) :=",
                      "  [" + ",\n   ".join(pairs) + "]", "",
                      f"theorem {name} (k : Nat) {{x : Coded.Word 10}} (w : x.length = 18)",
                      f"    (h : total x ∈ set{name}.map Prod.fst) :",
                      f"    let input := num row{p} (3+k) ({numbers(a)} ++ x ++ {numbers(b)})",
                      f"    Ordinary.orbit 10 input {n} = num row{q} (3+k) middle{q} ∧",
                      f"    ∀ j, j ≤ {n} → Ordinary.orbit 10 input j ≠",
                      "       Ordinary.rev 10 (Ordinary.orbit 10 input j) := by",
                      f"  exact merge (p:=row{p}) (q:=row{q}) (es:=path{p}.take {n})",
                      f"    (n:={n}) (a:={numbers(a)}) (b:={numbers(b)}) middle{q} set{name}",
                      "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (3+k) w h",
                      "", "#print axioms " + name, ""]
            keys.append("DecimalMerge." + name)
        y = pad(y)
    lines += ["end DecimalMerge", ""]
    return "\n".join(lines), keys


def proof(data, write):
    name = "DecimalMergers"
    src, keys = programs(data)
    path = ROOT/"formal"/(name+".lean")
    if write:
        path.write_text(src)
    check(path.read_text() == src, "generated merger proof")
    modules = (*fixed.batch.MODULES[:-1], "DecimalTrackFrames", "DecimalMerge", name)
    kernels = fixed.batch.proof_replay
    with TemporaryDirectory() as tmp:
        info = kernels.verify(Path(tmp), modules, keys+["DecimalMerge.merge"])
    info["inputs"] = {m: kernels.replay.digest(ROOT/"formal"/(m+".lean")) for m in modules}
    store(ROOT/"results/decimal_basin_lean.json", info, write)
    print("Replayed", info["declarations_checked"], "declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cuda", action="store_true")
    parser.add_argument("--long", action="store_true", help="also replay ten million additions")
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = verify(args.cuda)
    store(REPORT, data, args.write)
    if args.long:
        result = trajectory(data["merge"]["target"], 10*HORIZON, args.cuda)
        store(ROOT/"results/decimal_basin_long.json", result, args.write)
    if args.lean:
        proof(data, args.write)


if __name__ == "__main__":
    main()
