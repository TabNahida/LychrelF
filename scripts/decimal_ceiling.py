"""Bound the depth of any later visit to the twelve-step decimal pattern.

The native solver works backwards along complete seven-pair vectors and
runs through the finite middles using moving cuts. This checker extends
a time graph from one to seven pairs. It uses a stationary cut and whole
integer arithmetic for the short terminal computation.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict, deque
from functools import cache
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_tracking as t, decimal_exterior as e  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_ceiling.json"
BASE = 34
DEPTH = 7


def q_at(ex, d, i):
    return sum(t.digits(ex.at(d), ex.at(d+1))[i])


def frames(ex):
    """Derive the cut without using its radial label."""
    result = []
    reference = t.halves.frames()

    def outer(d, i):
        a, b, c, z = reference[i%12]
        return (a+2*b)[:d], (2*c+z)[-d:]

    for d in range(BASE, BASE+9):
        for i in range(4):
            x, y = outer(d, i)
            h, l = outer(d, i+1)
            a = int(x)+int(y[::-1])-10**(i == 3)*int(h)
            b, rem = divmod(int(x[::-1])+int(y)-int(l), 10**d)
            left, right = outer(d+1, i)
            q = int(left[-1])+int(right[0])
            check(not rem and (a, b) == ex.at(d)[i] and q == q_at(ex, d, i), "frame")
            for j in range(12):
                check(ex.at(d)[(j+4)%12] == ex.at(d+3)[j] and
                      q_at(ex, d, (j+4)%12) == q_at(ex, d+3, j), "growth rotation")
            result.append((a, b, q))
    return result


def letters():
    """Forward column relations, including both assignments at a low shift."""
    result = {}
    for mode in "OHL":
        for u in range(4 if mode == "O" else 22):
            row = t.paired.local(10, mode, t.unpack(mode, u))
            result[mode, u] = [(q, r, (mode, t.pack(mode, dest)))
                               for q, paths in row.items() for r, dest, *_ in paths]
    return result


def start(ex, moving):
    vertices = []
    arcs = []
    for d in range(9):
        for i in range(4):
            j = len(vertices)
            vertices.append((d, i, 0))
            u = ex.at(BASE+d)
            mode = "H" if i == 3 else "O"
            arcs.append((j, 4*((d+3)%9) if i == 3 else j+1, (mode, t.pack(mode, u[i]))))
            if moving and i == 3:
                a, b = u[i]
                h, l = t.digits(u, ex.at(BASE+d+1))[i+1]
                arcs.append((j, 4*((d+4)%9), ("L", t.pack("L", (a-h, b-l)))))
    return vertices, arcs


def lift(ex, vertices, arcs, rules, k):
    """Attach one more sum. Keep all vertices which can reach a regular row."""
    masks = [0]*len(vertices)
    queue = deque()
    expected = [q_at(ex, BASE+d+k, i) for d, i, _ in vertices]
    for j, (_, _, matches) in enumerate(vertices):
        if matches == k:
            masks[j] = 1 << expected[j]
            queue.append(j)
    incoming = defaultdict(list)
    for v, w, u in arcs:
        incoming[w].append((v, u))

    @cache
    def pre(u, m):
        a = 0
        for q, r, _ in rules[u]:
            if m & (1 << r):
                a |= 1 << q
        return a

    while queue:
        w = queue.popleft()
        for v, u in incoming[w]:
            extra = pre(u, masks[w]) & ~masks[v]
            if extra:
                masks[v] |= extra
                queue.append(v)
    del incoming
    pre.cache_clear()
    return masks, expected


def expand(vertices, arcs, rules, k, masks, expected):
    offsets, nodes = [], []
    for j, (d, i, matches) in enumerate(vertices):
        offsets.append(len(nodes))
        bits = masks[j]
        while bits:
            q = (bits & -bits).bit_length()-1
            bits &= bits-1
            nodes.append((d, i, matches + int(matches == k and q == expected[j])))
    rows = []
    for v, w, u in arcs:
        if masks[v] and masks[w]:
            for q, r, label in rules[u]:
                if masks[v] >> q & 1 and masks[w] >> r & 1:
                    a = offsets[v]+(masks[v] & ((1 << q)-1)).bit_count()
                    b = offsets[w]+(masks[w] & ((1 << r)-1)).bit_count()
                    rows.append((a, b, label))
    return nodes, rows


def passage(ex, rules):
    graph = start(ex, True)
    record = []
    for k in range(DEPTH):
        masks, expected = lift(ex, *graph, rules, k)
        graph = expand(*graph, rules, k, masks, expected)
        record.append(list(map(len, graph)))
    nodes, arcs = graph
    incoming = []
    active = [True]*len(nodes)
    for depth in range(4):
        bad = sum(live and not n for live, (_, _, n) in zip(active, nodes, strict=True))
        incoming.append([sum(active), bad])
        if depth < 3:
            next_row = [False]*len(nodes)
            for v, w, (mode, _) in arcs:
                if mode == "L" and active[v]:
                    next_row[w] = True
            for i in range(3):
                for v, w, (mode, _) in arcs:
                    if mode == "O" and nodes[v][1] == i and next_row[v]:
                        next_row[w] = True
            active = next_row
    check(incoming[-1][1] == 0 and incoming[-1][0] > 0, "unforced pair")
    return dict(levels=record, shifts=incoming)


def trial_prefix(ex, d, k, parents, reverse):
    """Only the first two prescribed pairs of the thirteen-digit middle.
    Leave the next pair open and solve for its possible starting sums.
    """
    n = 10**k
    times = []
    for j in range(9):
        i = (j+3)%12
        a, b = ex.at(d)[i]
        level = min(k, ((j+4)//4+1)//2)
        want = tuple(q_at(ex, d+h, (i+1)%12) for h in range(level))
        times.append((n*a, b, 10 if i%4 == 3 else 1, want))

    @cache
    def allowed(i, h, l):
        if i == len(times):
            return e.SUMS
        delta, bit, scale, want = times[i]
        c, x = divmod(l+bit, n)
        h += delta
        result = 0
        for y in range(max(0, h//scale), min(n, (h+1)//scale+1)):
            if any(y//10**(k-1-j)%10+x//10**j%10 != q for j, q in enumerate(want)):
                continue
            u = e.pack("O" if scale == 1 else "H", h-scale*y, c)
            tail = allowed(i+1, y+reverse[x], x+reverse[y])
            if tail:
                result |= e.pre(u, tail) & e.SUMS
        return result

    filtered = []
    for prefix, _ in parents:
        for q in range(19):
            p = prefix+(q,)
            h = sum(a*10**j for j, a in enumerate(reversed(p)))
            l = sum(a*10**j for j, a in enumerate(p))
            mask = allowed(0, h, l)
            if mask:
                filtered.append((p, mask))
    allowed.cache_clear()
    return filtered


def horizon(ex, d):
    """Keep the same exterior throughout. Only the middle is changing."""
    steps = []
    for j in range(72):
        i = (j+3)%12
        a, b = ex.at(d)[i]
        length = 13+(j+3)//4
        after = 13+(j+4)//4
        target = [q_at(ex, d+h, (i+1)%12) for h in range(8)]
        steps.append((10**length*a+b, 10**after, after, target))
    return steps


def follow(steps, value):
    # value already includes the initial middle and its reversal.
    for j, (delta, bound, width, target) in enumerate(steps):
        y = value+delta
        if not 0 <= y < bound:
            return j
        digits = str(y).zfill(width)
        if ord(digits[0])+ord(digits[-1])-96 != target[0]:
            return j
        if j >= 8:
            if ord(digits[1])+ord(digits[-2])-96 != target[1]:
                return j
            check(any(ord(digits[h])+ord(digits[-1-h])-96 != target[h] for h in range(2, 8)),
                  "deep visit")
        value = y+int(digits[::-1])
    raise ValueError("increase the time horizon")


def short(ex):
    rows = [[((), e.SUMS)] for _ in range(9)]
    trace = []
    for k in range(1, 6):
        rev = [int(str(j).zfill(k)[::-1]) for j in range(10**k)]
        rows = [trial_prefix(ex, BASE+j, k, row, rev) for j, row in enumerate(rows)]
        trace.append(sum(mask.bit_count() for row in rows for _, mask in row))
        print("filter", k, trace[-1], flush=True)
    counts = Counter()
    for j, row in enumerate(rows):
        steps = horizon(ex, BASE+j)
        for p, mask in row:
            fixed = sum(q*(10**h+10**(12-h)) for h, q in enumerate(p))
            for q in range(19):
                if mask >> q & 1:
                    for center in range(10):
                        x = fixed+q*(10**5+10**7)+2*center*10**6
                        n = follow(steps, x)
                        if n >= 9:
                            counts[n] += 1
        print("phase", j, sum(counts.values()), flush=True)
    return dict(filter=trace, checks=10*trace[-1],
                durations=[counts[i] for i in range(9, max(counts)+1)])


def stable(ex, r, length, rules):
    """Bi-infinite walks at a stationary cut. Iterated source and sink
    removal keeps every state that recurs arbitrarily late on a ray.
    """
    nodes = [(r+3*(i//4), i%4, 0) for i in range(12)]
    arcs = [(i, (i+1)%12, (mode, t.pack(mode, ex.at(BASE+r)[i])))
            for i, mode in enumerate(t.MODES)]
    for k in range(length):
        masks = [e.SUMS]*len(nodes)

        @cache
        def image(u, mask, back):
            result = 0
            for l, h, _ in rules[u]:
                a, b = (h, l) if back else (l, h)
                if mask >> a & 1:
                    result |= 1 << b
            return result

        for reverse in (True, False):
            while True:
                new = [0]*len(nodes)
                for v, w, u in arcs:
                    a, b = (w, v) if reverse else (v, w)
                    new[b] |= image(u, masks[a], reverse)
                new = [a & b for a, b in zip(masks, new, strict=True)]
                if masks == new:
                    break
                masks = new
        image.cache_clear()
        expected = [q_at(ex, BASE+d+k, i) for d, i, _ in nodes]
        nodes, arcs = expand(nodes, arcs, rules, k, masks, expected)
    future = [z for _, _, z in nodes]
    while True:
        changed = False
        for v, w, _ in arcs:
            if future[v] < future[w]:
                future[v] = future[w]
                changed = True
        if not changed:
            break
    bounds = Counter(future[v] for v, (_, _, z) in enumerate(nodes) if not z)
    return dict(residue=(BASE+r)%3, pairs=length, vertices=len(nodes), edges=len(arcs),
                failure=sum(bounds.values()), later=max(bounds, default=None))


def departures(ex):
    # Only one extra pair is needed here. The thirty-state test includes
    # all nineteen sums as well as the empty and one-digit middle.
    counts = Counter()
    for d, i, path, _ in ex.data:
        if d > 73:
            continue
        pattern = t.dl.rotate(t.BITS, i)
        gate = bytes(e.pack("H" if bit == "1" else "O", a, b)
                     for bit, (a, b) in zip(pattern, t.dl.rotate(path[-1], i), strict=True))
        if e.possible(gate):
            loss = 0
            for j in range(12):
                sums = list(map(sum, t.pairs(path, j)))
                for h, z in enumerate(sums):
                    if z != q_at(ex, d-7+h, j):
                        loss = max(loss, 7-h)
                        break
            counts[loss] += 1
    check(max(counts) == 6, "departure distance")
    return [counts[i] for i in range(7)]


def example():
    """The depth really is 71 at time zero, even for sums."""
    x = ("523346988601594093292979746952320229241820229241820229241820229241820229481"
         "3000033027042933027042933027042933027042933023258647079293390385107880633325")
    y = str(int(x)+int(x[::-1]))
    for i, s, target in ((3, x, 71), (4, y, 76)):
        a, u, v, b = t.halves.frames()[i]
        left, right = a+6*u, (6*v+b)[::-1]
        d = next((j for j in range(len(s)//2) if
                  int(s[j])+int(s[-1-j]) != int(left[j])+int(right[j])), len(s)//2)
        check(d == target, "sharp example")
    check(71+76+4 == len(x) and len(y) == 152, "example widths")
    return [x, y]


def verify():
    ex = t.Exterior()
    rules = letters()
    table = frames(ex)
    graph = passage(ex, rules)
    print("passage", graph["shifts"][-1], flush=True)
    tails = [stable(ex, j, k, rules) for j, k in enumerate((6, 7, 6))]
    check([r["later"] for r in tails] == [None, 3, 1], "oscillation")
    data = short(ex)
    with TemporaryDirectory() as tmp:
        source = Path(tmp)/"frames"
        source.write_text("".join(f"{a} {b} {q}\n" for a, b, q in table))
        raw = t.db.run("decimal_ceiling", source=source).splitlines()
    expected = ["B %d %d" % tuple(graph["levels"][-1])]
    expected.extend(f"S {j} {n} {w}" for j, (n, w) in enumerate(graph["shifts"]))
    check(len(raw) == len(expected)+1 and raw[:-1] == expected, "reverse graph")
    mark, trials, *row = raw[-1].split()
    check(mark == "M" and int(trials) == 17*19**5*10 and
          data["durations"] == list(map(int, row)), "moving vs stationary cut")
    data["native_trials"] = int(trials)
    return dict(passage=graph, terminal=data, example=example(),
                losses=departures(ex), recurrent=tails)


def proof(write):
    from scripts import decimal_batch as batch
    modules = (*batch.MODULES[:-1], "DecimalTrackFrames", "DecimalCeiling",
               "DecimalCeilingExample")
    replay = batch.proof_replay
    keys = ["ramp", "crossing", "ceiling", "comparison", "sharp"]
    with TemporaryDirectory() as tmp:
        info = replay.verify(Path(tmp), modules, ["DecimalCeiling."+k for k in keys])
    info["inputs"] = {m: replay.replay.digest(ROOT/"formal"/(m+".lean")) for m in modules}
    store(ROOT/"results/decimal_ceiling_lean.json", info, write)
    print("Replayed", info["declarations_checked"], "declarations", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    store(REPORT, verify(), args.write)
    if args.lean:
        proof(args.write)


if __name__ == "__main__":
    main()
