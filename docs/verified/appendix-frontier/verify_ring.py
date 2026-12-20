#!/usr/bin/env python3
"""Check the last base-six rotation class by three independent implementations."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
WORD = "000101001010101001010011"
SPANS = tuple(len(x)+1 for x in WORD.split("1")[:-1])
L = len(SPANS)


def check(ok, why):
    if not ok:
        raise ValueError(why)


def unit(n):
    return 1 << (2*n-1)


def local(n):
    # Supply both independent carry words, one from each side.
    # Every intermediate ordinary column determines the two output
    # digits directly. The last high digit is delayed by one layer.
    for start in range(11):
        for left in range(1 << n):
            for right in range(1 << n):
                i, o, q = 0, 0, start
                for j in range(n-1):
                    c, H = left >> j & 1, right >> j & 1
                    C, x = divmod(q+c, 6)
                    h, y = divmod(q+H, 6)
                    o += (c+2*h)*4**j
                    i += (C+2*H)*4**j
                    q = x+y
                c, h = left >> (n-1), right >> (n-1)
                z = q-6*h
                if -1 <= z <= 5:
                    C, x = divmod(q+c, 6)
                    inner = i+(C+2*(z+1))*4**(n-1)
                    for y in range(6):
                        yield (n, inner, start, x+y, o+(c+2*(y+1-h))*4**(n-1))


def dual(n, label):
    return 7*unit(n)-1-label


def stable(d):
    first, v = d, []
    for length in SPANS:
        a = 0
        for j in range(length):
            q, r = divmod(2*d, 6)
            d = r+q
            a += (q+2*(r+1 if j+1 == length else q))*4**j
        v.append(a)
    check(d == first and v != [unit(n) for n in SPANS], "nontrivial inner cut")
    return v


def trim(g):
    # Use exact Python integers for the tuples of pair sums. A phase
    # stores its own list, so different phases never identify vertices.
    while True:
        size = sum(map(len, g))
        if not size:
            return
        for k in range(L):
            sources = {b for _, b, _, _ in g[k-1]}
            g[k] = [e for e in g[k] if e[0] in sources]
        for k in reversed(range(L)):
            sinks = {a for a, _, _, _ in g[(k+1) % L]}
            g[k] = [e for e in g[k] if e[1] in sinks]
        if size == sum(map(len, g)):
            return


def cyclic(g):
    """Exact 20-step acceptance with a distinguished changed label.

    Use integers as sets of start identities. Their lower half stores
    all paths and the upper half stores paths with a changed first layer.
    Split each accepted walk at every possible edge and collect supports.
    """
    if any(not group for group in g) or not any(e[3] for group in g for e in group):
        return [[] for _ in range(L)]
    k = min(range(L), key=lambda j: len({e[0] for e in g[j]}))
    starts = sorted({e[0] for e in g[k]})
    width = len(starts)
    bits = (1 << width)-1
    one = {a: 1 << j for j, a in enumerate(starts)}
    traces = [one]
    for j in range(2*L-1):
        new = defaultdict(int)
        row = traces[-1]
        for a, b, _, change in g[(k+j) % L]:
            mask = row.get(a, 0)
            if change:
                mask |= (mask & bits) << width
            new[b] |= mask
        traces.append(new)
    back = one
    keep = [bytearray(len(group)) for group in g]
    for j in reversed(range(2*L)):
        h = (k+j) % L
        row = traces.pop()
        new = defaultdict(int)
        for r, (a, b, _, change) in enumerate(g[h]):
            end = back.get(b, 0)
            if change:
                end |= (end & bits) << width
            new[a] |= end
            start = row.get(a, 0)
            if ((start >> width) & end) or ((end >> width) & start):
                keep[h][r] = 1
        back = new
    return [[e for e, flag in zip(group, tests, strict=True) if flag]
            for group, tests in zip(g, keep, strict=True)]


def ranks(g):
    """Ranks of all contiguous splits, with labelled edge occurrences."""
    starts = sorted({e[0] for e in g[0]})
    seed = {v: (1 << i, 0) for i, v in enumerate(starts)}

    def advance(group, masks, reverse):
        out = {}
        for a, b, _, mark in group:
            if reverse:
                a, b = b, a
            i, j = masks[a]
            x, y = out.get(b, (0, 0))
            out[b] = (x, y | i | j) if mark else (x | i, y | j)
        return out

    stack = [seed]
    for k in range(2*L-1):
        stack.append(advance(g[k % L], stack[-1], False))
    back = seed
    out = []
    for k in range(2*L-1, 0, -1):
        row = stack.pop()
        back = advance(g[k % L], back, True)
        positive = both = 0
        for v, (p, q) in row.items():
            x, y = back[v]
            positive += ((p & y) | (q & (x | y))).bit_count()
            both += (p & q & x & y).bit_count()
        out.append((positive, both))
    return [z for pair in reversed(out) for z in pair]


def python_audit(invert, seed, audit_ranks):
    middle = stable(seed)
    check([dual(n, i) for n, i in zip(SPANS, middle)] == stable(5-seed), "middle complement")
    graph = [[(0, 0, i, False)] for i in middle]
    for depth in range(1, 150):
        lift = [[(11*a+x, 11*b+y, v, mark if depth > 1 else v != i)
                 for a, b, i, mark in links for x, y, v in invert[n, i]]
                for n, links in zip(SPANS, graph, strict=True)]
        trim(lift)
        graph = cyclic(lift)
        del lift
        arcs = sum(map(len, graph))
        vertices = sum(len({e[0] for e in group}) for group in graph)
        changed = sum(e[3] for group in graph for e in group)
        values = ranks(graph)
        for d in (seed, 5-seed):
            audit_ranks.append([d, depth, *values])
            out = [[e for e in links if e[2] == (unit(n) if d == seed else dual(n, unit(n)))]
                   for n, links in zip(SPANS, graph, strict=True)]
            exterior = sum(map(len, out))
            trim(out)
            check(not any(cyclic(out)), "outside reached")
            yield [d, depth, arcs, vertices, changed, exterior, 0]
        if depth % 5 == 0 or not arcs:
            print("Python", seed, 5-seed, "depth", depth, "arcs", arcs, flush=True)
        if arcs == 0:
            return
    raise ValueError("unfinished Python search")


def parse(data):
    return [list(map(int, row.split())) for row in data.splitlines()]


def main(tmp):
    subset = json.loads((ROOT/"frontier.json").read_bytes())["six"]
    check(WORD*2 == subset["omitted"] and L == 10 and len(WORD) == 24, "wrong pattern")
    tables = Counter(edge for n in range(1, 5) for edge in local(n))
    check(tables.total() == 13032, "transition total")
    check(tables == Counter((n, dual(n, i), 10-x, 10-y, dual(n, v))
                            for n, i, x, y, v in tables.elements()), "complement bijection")
    invert = defaultdict(list)
    for n, i, x, y, v in tables.elements():
        invert[n, i].append((x, y, v))
    out = {}
    sources = [Path(__file__), ROOT/"frontier.json"]
    for name, compiler, flags, scale in (
            ("six_ring", "g++", ["-O3"], 1),
            ("audit_six_ring", "clang++", ["-O2", "-fsanitize=undefined", "-fno-sanitize-recover=all"], 2)):
        src, exe = ROOT/(name+".cpp"), tmp/name
        sources.append(src)
        subprocess.run([compiler, "-Wall", "-Wextra", "-std=c++20", *flags, src, "-o", exe],
                       check=True, timeout=180)
        data = subprocess.check_output([exe, "--table"], timeout=90)
        check(tables == Counter(map(tuple, parse(data))), name+" table")
        coverage = sorted(parse(subprocess.check_output([exe], timeout=1800)))
        if scale == 1:
            rank_data = parse(subprocess.check_output([exe, "--ranks"], timeout=1800))
            check(all(len(r) == 40 for r in rank_data), "19 cuts")
        check(all(len(r) == 7 and all(v % scale == 0 for v in r[2:]) for r in coverage),
              "full and reduced period counts")
        out[name] = [r[:2]+[v//scale for v in r[2:]] for r in coverage]
        print("Verified", name, "layers", len(coverage), flush=True)
    check(out["six_ring"] == out["audit_six_ring"], "independent C++ counts")
    audit_ranks = []
    rows = sorted(r for seed in (1, 2) for r in python_audit(invert, seed, audit_ranks))
    check(rank_data == sorted(audit_ranks), "flattening ranks")
    rank_table = [[d, k, *[p+q for p, q in zip(items[::2], items[1::2], strict=True)]]
                  for d, k, *items in rank_data]
    peak = max(max(r[2:]) for r in rank_table)
    print("Checked", len(rank_data)*19, "matrix ranks. Maximum", peak)
    check(rows == out["six_ring"], "Python layer counts")
    check([r[:2] for r in rows if not r[2]] == [[1, 8], [2, 76], [3, 76], [4, 8]], "stopping")
    return dict(base=6, period=48, growth=20, temporal_groups=2*L, pattern=WORD*2,
                local_transitions=tables.total(), max_arcs=max(r[2] for r in rows),
                depth={str(d): k for d, k, count, *_ in rows if not count},
                columns=["digit", "depth", "edges", "vertices", "changed", "exterior", "exterior_walks"],
                normalized_counts=rows, cut_ranks=rank_table, maximum_rank=peak,
                files={p.name: sha256(p.read_bytes()).hexdigest() for p in sources})


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        report = main(Path(tmp))
    path = ROOT/"rings.json"
    if args.write:
        path.write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
    check(report == json.loads(path.read_bytes()), "saved layers")
    print("All 168 layers match. Final period-48 rotation class excluded in base six.")
