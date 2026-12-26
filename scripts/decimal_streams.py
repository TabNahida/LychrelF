"""Infinite decimal exterior paths, entropy and finite carry guarantees."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict, deque
from functools import cache
from hashlib import sha256
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf import paired  # noqa: E402
from scripts.decimal_palindrome import encode, least_and_count  # noqa: E402
from scripts.decimal_spacing import add  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

EIGHT = "01"*4
ELEVEN = "00001110001"
TWELVE = "0001"*3
REPORT = ROOT/"results/decimal_streams.json"


def complement(bits, word):
    return "".join(chr(97+(21 if c == "1" else 3)-(ord(w)-97))
                   for c, w in zip(bits, word, strict=True))


def canonical(bits, word, reflect=True):
    words = [word[i:]+word[:i] for i in paired.rotations(bits)]
    if reflect:
        words += [complement(bits, w) for w in words]
    return min(words)


def trim(graph):
    """The greatest set with a successor. Count rounds to remove finite tails."""
    parents = defaultdict(list)
    for u, ws in graph.items():
        for v in ws:
            parents[v].append(u)
    size = {u: len(ws) for u, ws in graph.items()}
    dead = [u for u, c in size.items() if not c]
    layers = []
    while dead:
        layers.append(len(dead))
        nxt = []
        for v in dead:
            for u in parents[v]:
                size[u] -= 1
                if not size[u]:
                    nxt.append(u)
        dead = nxt
    return {u: [v for v in ws if size[v]] for u, ws in graph.items() if size[u]}, layers


@cache
def radial(bits):
    """Only expand the small unquotiented graphs."""
    check(2 <= len(bits) <= 12, "small schedule required")
    pattern = paired.modes(bits)
    vertices = [()]
    seen = {()}
    graph = {}
    for u in vertices:
        choices = list(paired.exterior_steps(10, pattern, u))
        check(len(set(choices)) == len(choices), "duplicated edge")
        graph[u] = choices
        for v in choices:
            if v not in seen:
                seen.add(v)
                vertices.append(v)
        check(len(seen) <= 250000, "graph size limit")
    return graph


@cache
def live_graph(bits):
    live, layers = trim(radial(bits))
    pattern = paired.modes(bits)
    arcs = {(u,v): paired.labels(10, pattern, u, v)
            for u, vs in live.items() for v in vs}
    return live, arcs, layers


def components(g):
    """Strong components by two iterative passes."""
    seen, order = set(), []
    reverse = defaultdict(list)
    for u, row in g.items():
        for v in row:
            reverse[v].append(u)
    for start in g:
        stack = [(start, False)]
        while stack:
            v, exit_vertex = stack.pop()
            if exit_vertex:
                order.append(v)
            elif v not in seen:
                seen.add(v)
                stack.append((v, True))
                stack.extend((x, False) for x in g[v])
    out = []
    seen.clear()
    for start in reversed(order):
        if start in seen:
            continue
        vs = [start]
        seen.add(start)
        for v in vs:
            for u in reverse[v]:
                if u not in seen:
                    vs.append(u)
                    seen.add(u)
        if len(vs) > 1 or start in g[start]:
            out.append(set(vs))
    return sorted(out, key=len, reverse=True)


def simple_tails(g):
    """Read every path until a forced terminal cycle. Depth excludes the root."""
    tails = []
    def enter(v, path):
        if v in path:
            i = path.index(v)
            check(all(len(g[u]) == 1 for u in path[i:]), "nonterminal cycle")
            tails.append((i-1, len(path)-i))
            return
        for u in g[v]:
            enter(u, path+[v])
    enter((), [])
    return [list(t) for t in sorted(tails)]


def signature(bits):
    g, arcs, layers = live_graph(bits)
    return dict(schedule=bits, live=len(g)-int(bool(g)), edges=len(arcs),
                finite=sum(layers), longest=len(layers))


def primitive_graphs():
    rows = []
    for g in range(2, 5):
        for bits in paired.schedules(10, 8, g):
            r = signature(bits)
            check(bool(r["live"]) == (bits == EIGHT), "other 8-step graph")
            rows.append(r)
    check(len(rows) == 5, "endpoint schedules")
    for bits in (ELEVEN, TWELVE):
        r = signature(bits)
        r["tails"] = simple_tails(live_graph(bits)[0])
        rows.append(r)
    return rows


def fork_edges(g, arcs, group, phase):
    """Collapse deterministic strings within the main recurrent component."""
    def label(v):
        w = encode(EIGHT, v)
        if phase is None:
            return canonical(EIGHT, w)
        return min(w, complement(EIGHT, w))

    def weight(v, w):
        if phase is None:
            return 1
        q = sum(arcs[v, w][phase])
        return min(q+1, 19-q)

    inside = {u: [v for v in g[u] if v in group] for u in group}
    forks = {u for u in group if len(inside[u]) > 1}
    check(len(forks) == 48, "branching vertex count")
    graph = {}
    for u in forks:
        row = []
        for v in inside[u]:
            length = 1
            scale = weight(u, v)
            while v not in forks:
                w, = inside[v]
                scale *= weight(v, w)
                v = w
                length += 1
                check(length <= len(group), "missed fork")
            row.append((label(v), length, scale))
        record = sorted(row)
        check(len(row) == 2 and graph.setdefault(label(u), record) == record, "nonuniform class")
    return dict(sorted(graph.items()))


DEN = 10**8


def prove_side(graph, n, lower):
    """A positive sub- or super-eigenvector, certified with integers only."""
    size = 10**22
    degree = max(t for row in graph.values() for _, t, _ in row)
    scaled = {u: [(v, a*DEN**t*n**(degree-t)) for v,t,a in row] for u,row in graph.items()}
    factor = n**degree
    rounded = {u: [(v, a*size//factor) for v,a in row] for u,row in scaled.items()}
    vector = dict.fromkeys(graph, size)
    for k in range(2001):
        # Rounding only proposes a vector. Every accepted inequality is exact.
        if k % 50 == 0:
            check(min(vector.values()) > 0, "positive vector")
            diff = [sum(a*vector[v] for v,a in row)-factor*vector[u] for u,row in scaled.items()]
            if (lower and min(diff) > 0) or (not lower and max(diff) < 0):
                return list(vector.values())
        new = {u: a*vector[v]+b*vector[w] for u, ((v,a), (w,b)) in rounded.items()}
        top = max(new.values())
        vector = {u: x*size//top for u, x in new.items()}
    raise ValueError("interval not certified")


def rates():
    g, arc, _ = live_graph(EIGHT)
    classes = components(g)
    check(list(map(len, classes)) == [1056, 20, 20], "cyclic components")
    records = []
    for i, a in ((None,105343350), (0,708664254), (1,544142034)):
        graph = fork_edges(g, arc, classes[0], i)
        check(len(graph) == (6 if i is None else 24), "fork classes")
        smaller = []
        for block in classes[1:]:
            product = 1
            for u in block:
                v, = [w for w in g[u] if w in block]
                if i is not None:
                    q = sum(arc[u, v][i])
                    product *= min(q+1, 19-q)
            check(product*DEN**len(block) < a**len(block), "secondary cycle")
            smaller.append(product)
        records.append(dict(phase=i, forks=graph, secondary=smaller, numerator=a, denominator=DEN,
                            lower=prove_side(graph, a, True), upper=prove_side(graph, a+1, False)))
    return records


def deterministic(i, sums):
    """Subset construction. Count words once even for ambiguous labels."""
    g, arc, _ = live_graph(EIGHT)
    vertices = [frozenset({()})]
    ids = {vertices[0]: 0}
    paths = []
    for states in vertices:
        merge = defaultdict(set)
        for u in states:
            for v in g[u]:
                label = arc[u, v][i]
                merge[sum(label) if sums else label].add(v)
        row = []
        for q, choices in sorted(merge.items()):
            target = frozenset(choices)
            if target not in ids:
                ids[target] = len(vertices)
                vertices.append(target)
            row.append((q, ids[target]))
        paths.append(row)
    return paths


def count(i, kind, depths=(1, 8, 43, 100, 200, 400)):
    check(i in (0, 1) and kind in ("digits", "sums", "inputs") and min(depths) > 0, "count")
    paths = deterministic(i, kind != "digits")
    layer = {0: 1}
    values = []
    for d in range(1, max(depths)+1):
        after = defaultdict(int)
        for u, y in layer.items():
            for q, v in paths[u]:
                factor = 1
                if kind == "inputs":
                    factor = min(q+1, 19-q)-int(d == 1 and q <= 9)
                after[v] += factor*y
        layer = after
        if d in depths:
            values.append([d, sum(layer.values())])
    return dict(phase=i, labels=kind, states=len(paths), transitions=sum(map(len, paths)),
                counts=values)


def matches(seq, phase):
    """Does a list of outer sums extend to an infinite eight-step path?"""
    g, arcs, _ = live_graph(EIGHT)
    choices = {()}
    for q in seq:
        choices = {v for u in choices for v in g[u] if sum(arcs[u, v][phase]) == q}
        if not choices:
            return False
    return True


@cache
def labels(u, v):
    return tuple(paired.labels(10, paired.modes(EIGHT), u, v))


def consume(row, phase, start):
    """Read one pair from outside in. The pending transition is 'phase'."""
    if start and EIGHT[phase] == "0":
        return phase, 0
    for k in (0, 1):
        if sum(row[phase]) == 9:
            return phase, k
        phase = (phase-1) % 8
        if EIGHT[phase] == "0":
            return phase, k+1
    raise ValueError("two consecutive overflows")


def protect_graph(g, all_starts=False):
    roots = g.keys() if all_starts else [()]
    nodes = [(u, i, True) for u in roots for i in range(8)]
    count = len(nodes)
    ids = {s: j for j, s in enumerate(nodes)}
    adj = []
    for u, i, start in nodes:
        row = []
        for v in g[u]:
            j, k = consume(labels(u, v), i, start)
            target = (v, j, False)
            if target not in ids:
                ids[target] = len(nodes)
                nodes.append(target)
            row.append((ids[target], k))
        adj.append(row)
    return adj, count


def minima(adj, roots, depth):
    costs = dict.fromkeys(range(roots), 0)
    profile = []
    for _ in range(depth):
        new = {}
        for u, cost in costs.items():
            for v, k in adj[u]:
                if v not in new or cost+k < new[v]:
                    new[v] = cost+k
        costs = new
        profile.append(min(costs.values()))
    return costs, profile


def guarantee(d, infinite=True):
    offsets = (14,14,15,16,18) if infinite else (12,13,15,16,16)
    check(d >= (43 if infinite else 54), "outside linear range")
    return (d//5)*6+offsets[d%5]


def protection(infinite):
    g = live_graph(EIGHT)[0] if infinite else radial(EIGHT)
    first = 43 if infinite else 54
    adj, roots = protect_graph(g)
    costs, profile = minima(adj, roots, first)
    # The starting digit pairs force unequal digits in the image. For
    # the sum-only version also check for an odd sum in the input.
    initial, odd = [], []
    for u in g[()]:
        if g[u]:
            initial.append(labels((), u))
    check(initial == [((1, 7), (9, 8))*4], "first pair")
    for phase in range(8):
        vs = {()}
        for d in range(1, first+1):
            vs = {v for u in vs for v in g[u] if sum(labels(u,v)[phase]) % 2 == 0}
            if not vs:
                odd.append(d)
                break
    check(len(odd) == 8, "possible palindrome")

    def f(i):
        return guarantee(i, infinite)

    # At a vertex store an upper bound for f(d) minus cost, grouped
    # by d mod 5. Generate it by relaxation, then check every edge.
    moves = {d%5: f(d+1)-f(d) for d in range(first,first+5)}
    bounds = {(u, first%5): f(first)-a for u, a in costs.items()}
    work = deque(bounds)
    visits = 0
    while work:
        u, r = work.popleft()
        visits += 1
        check(visits <= 10000000, "potential did not settle")
        h = bounds[u,r]+moves[r]
        for v, k in adj[u]:
            z = (v, (r+1)%5)
            if z not in bounds or bounds[z] < h-k:
                bounds[z] = h-k
                work.append(z)
    check(max(bounds.values()) == 0, "linear lower bound")
    check(all(bounds[u, first%5] >= f(first)-a for u,a in costs.items()), "initial bound")
    for (u, r), top in bounds.items():
        check(all(bounds[v,(r+1)%5] >= top+moves[r]-k for v,k in adj[u]), "transition bound")
    result = dict(nodes=len(adj), edges=sum(map(len, adj)), first_odd=odd, costs=profile,
                  offsets=[f(100+r)-120 for r in range(5)], states=len(bounds),
                  potential_sha256=sha256("".join(f"{u} {r} {h}\n" for (u,r),h in
                                                  sorted(bounds.items())).encode()).hexdigest())
    if infinite:
        # Tight from this width onwards. Follow only edges with exactly
        # the prescribed increase and find a repeating nonempty set.
        fringe = frozenset(u for u,a in costs.items() if a == f(first))
        seen = {}
        d = first
        while (fringe, d%5) not in seen:
            check(fringe and d < 2000, "no tight ray")
            seen[fringe, d%5] = d
            fringe = frozenset(v for u in fringe for v,k in adj[u] if k == moves[d%5])
            d += 1
        t = seen[fringe,d%5]
        result["tight_cycle"] = [t,d-t]
        adj, roots = protect_graph(g, True)
        _, values = minima(adj, roots, 36)
        result["spare_pairs"] = [next(i for i,k in enumerate(values) if k >= p)
                                 for p in range(8,41,8)]
    return result


def sample(i, d=200):
    """Choose one extendible sum prefix, split it, and check the actual orbit."""
    paths = deterministic(i, True)
    u = 0
    sums = []
    for _ in range(d):
        q, u = paths[u][0]
        sums.append(q)
    check(matches(sums, i), "sample prefix")
    left, right, copies = least_and_count(sums, True)
    x = left+right
    start = x
    t = guarantee(d)
    for _ in range(t):
        check(x != x[::-1], "unexpected palindrome")
        x = add(x)
    check(x != x[::-1], "unexpected final palindrome")
    return dict(phase=i, example=start, copies=copies, through=t, final=x)


def report():
    graphs = primitive_graphs()
    check(graphs[-2]["tails"] == [[28, 1]] and
          graphs[-1]["tails"] == [[33, 9]]*3+[[52, 1]]*3, "other infinite paths")
    return dict(graphs=graphs, rates=rates(),
                counts=[count(i, k) for i in range(2) for k in ("digits", "sums", "inputs")],
                extendible=protection(True), finite=protection(False),
                examples=[sample(i) for i in range(2)])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    data = report()
    store(REPORT, data, args.write)
    print("Verified decimal exterior growth and delay bounds.",
          "At 200 pairs:", guarantee(200), guarantee(200, False)+8)


if __name__ == "__main__":
    main()
