#!/usr/bin/env python3
"""Check every saved period-three language and its orbit-class growth."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.period_three_word import LANGUAGES, shortest_path

CENSUS = ROOT / "results/period_three_census.json"
REPORT = ROOT / "results/period_three_audit.json"


def check(valid, reason):
    if not valid:
        raise ValueError(reason)


def arithmetic(b, graph):
    """Two interpolation points for each of three identities, plus shorter entries."""
    def value(w):
        n = 0
        for d in w:
            n = n*b+d
        return n

    def add(x, y):
        check(x[0] and x != x[::-1], "palindrome or leading zero")
        check(value(x)+value(reversed(x)) == value(y), "integer identity")

    path, d = shortest_path(graph)

    def literal(i, k):
        digit = 2**i*d % (b-1)
        return [a[i+3] for a in path]+[digit]*k+[a[i] for a in reversed(path)]

    for k in (0, 1):
        a, b1, c = (literal(i, k) for i in range(3))
        add(a, b1)
        add(b1, c)
        add(c, literal(0, k+1))
    # For phases one and two remove their two equal central digits.
    # k=0,1 are finite exceptions. k>=2 follows directly from the full family.
    w = len(path)
    for i in (1, 2):
        digit = d*2**i % (b-1)
        check(path[-1][i] == path[-1][i+3] == digit, "shorter phase")
    for k in (0, 1):
        def reduced(i, size):
            word = literal(i, 0)
            return word[:w-1]+[2**i*d % (b-1)]*size+word[w+1:]
        x, y = reduced(1, k), reduced(2, k)
        if not k:
            # Compute the intervening odd-width phase zero literally.
            n = value(y)+value(reversed(y))
            temp = []
            while n:
                n, a = divmod(n, b)
                temp.append(a)
            z = temp[::-1]
        else:
            z = literal(0, 0)
        add(x, y)
        add(y, z)
        add(z, reduced(1, k+1))
    return len(path)


def local(data):
    """Reconstruct the carries along every edge, including arbitrary repeated paths."""
    b = data["base"]
    graph = [{} for _ in range(data["vertices"])]
    for u, v, *a in data["arcs"]:
        check(0 <= u < len(graph) and 0 <= v < len(graph), "vertex index")
        check(len(a) == 6 and all(type(x) is int and 0 <= x < b for x in a), "digits")
        check(tuple(a) not in graph[u], "duplicate label")
        graph[u][tuple(a)] = v
    for row in graph:
        check(len({(a[0], a[3]) for a in row}) == len(row), "phase-zero ambiguity")
    queue = [0]
    cuts = {0: None}
    for u in queue:
        for a, v in graph[u].items():
            next_cut = []
            for i in range(3):
                j = (i+1)%3
                c, h = cuts[u][i] if u else (0, int(i == 2))
                q = a[i]+a[i+3]
                C, x = divmod(q+c, b)
                check(x == a[j] and (u or a[3+i]), "low or exterior")
                if i == 2:
                    if u:
                        h = a[3]-h
                    else:
                        check(a[3] == 1, "missing leading one")
                    check(h in (0, 1) and -1 <= q-b*h < b, "overflow")
                    next_cut.append((C, q-b*h))
                else:
                    H = a[3+j]+b*h-q
                    check(H in (0, 1), "high carry")
                    next_cut.append((C, H))
            if v not in cuts:
                cuts[v] = next_cut
                queue.append(v)
            check(cuts[v] == next_cut, "inconsistent state")
    check(len(queue) == len(graph), "unreachable state")
    ends = {int(k): v for k, v in data["ends"].items()}
    check(len(ends) == 1, "terminal count")
    end, digit = next(iter(ends.items()))
    middle = []
    d = digit
    for i, (c, h) in enumerate(cuts[end]):
        middle.append(d)
        C, d = divmod(2*d+c, b)
        check(c == C and h == (d-c if i == 2 else c), "terminal carry")
    check(d == digit and graph[end][tuple(middle*2)] == end, "terminal loop")
    # For each phase traverse only edges with equal opposite digits.
    # The reachable subgraph must miss every accepting vertex.
    equal = []
    for i in range(3):
        queue = [0]
        seen = {0}
        for u in queue:
            for a, v in graph[u].items():
                if a[i] == a[i+3] and v not in seen:
                    queue.append(v)
                    seen.add(v)
        check(end not in seen, "palindromic path")
        equal.append(len(seen))
    return graph, end, digit, equal


def growth(graph, end):
    """Count first vertices of strongly connected components in topological order."""
    reverse = [[] for row in graph]
    for u, row in enumerate(graph):
        for v in row.values():
            reverse[v].append(u)
    live, work = {end}, [end]
    for u in work:
        for v in reverse[u]:
            if v not in live:
                live.add(v)
                work.append(v)
    check(len(live) == len(graph), "dead state")
    seen, order, stack = set(), [], [(0, False)]
    while stack:
        u, finished = stack.pop()
        if finished:
            order.append(u)
        elif u not in seen:
            seen.add(u)
            stack.append((u, True))
            stack.extend((v, False) for v in graph[u].values())
    classes, parts = {}, []
    for u in reversed(order):
        if u in classes:
            continue
        i = len(parts)
        part = [u]
        classes[u] = i
        for v in part:
            for t in reverse[v]:
                if t not in classes:
                    classes[t] = i
                    part.append(t)
        parts.append(part)
    cycles = []
    rank = [0]*len(parts)
    routes = [1]+[0]*(len(parts)-1)
    for i, part in enumerate(parts):
        edges = [classes[v] for u in part for v in graph[u].values()]
        internal = edges.count(i)
        if internal and part != [end]:
            cycles.append([len(part), internal])
            rank[i] += 1
        for j in edges:
            if j != i:
                check(j > i, "component order")
                rank[j] = max(rank[j], rank[i])
                routes[j] += routes[i]
    if any(e > n for n, e in cycles):
        return dict(kind="exponential", components=cycles)
    if cycles:
        return dict(kind="polynomial", degree=rank[classes[end]], components=cycles)
    return dict(kind="finite", count=routes[classes[end]])


def raw_moves(b, state):
    """Uncompressed entries. Guess the two ordinary high carries and solve for x0."""
    low, high, y = state or ((0, 0, 0), (0, 0, 1), 1)
    for H in (0, 1):
        for I in (0, 1):
            offset = 4*y+2*(low[0]+H)+low[1]+I+low[2]
            for r in range(-offset % b, 3*b, b):
                x, rest = divmod(r, 3)
                if rest:
                    continue
                A, x1 = divmod(x+y+low[0], b)
                a, y1 = divmod(x+y+H, b)
                if a != high[0] or (not state and not y1):
                    continue
                B, x2 = divmod(x1+y1+low[1], b)
                h, y2 = divmod(x1+y1+I, b)
                if h != high[1] or (not state and not y2):
                    continue
                C, x3 = divmod(x2+y2+low[2], b)
                if x3 != x:
                    continue
                for J in (0, 1):
                    g, z = divmod(x2+y2+J, b)
                    if g == high[2]:
                        yield ((A, B, C), (H, I, J), z), (x, x1, x2, y, y1, y2)


def compare_raw(hit, graph, end, digit):
    b = hit["base"]
    states = [()]
    parents = defaultdict(list)
    index = {(): 0}
    for u, s in enumerate(states):
        for target, lab in raw_moves(b, s):
            if target not in index:
                index[target] = len(states)
                states.append(target)
            parents[index[target]].append((u, lab))
    check(len(states) == hit["raw_vertices"] and sum(map(len, parents.values())) ==
          hit["raw_edges"], "raw graph counts")
    carries = tuple(int(2*(digit*2**i % (b-1)) >= b) for i in range(3))
    finish = index[carries, carries, digit]
    live, todo = {finish}, [finish]
    raw = defaultdict(lambda: defaultdict(set))
    for v in todo:
        for u, a in parents[v]:
            raw[u][a].add(v)
            if u not in live:
                live.add(u)
                todo.append(u)
    queue = [(0, frozenset({0}))]
    seen = set(queue)
    for u, subset in queue:
        check((u == end) == (finish in subset), "raw acceptance")
        moves = defaultdict(set)
        for v in subset:
            for lab, dest in raw[v].items():
                moves[lab].update(dest)
        check(moves.keys() == graph[u].keys(), "raw labels")
        for lab, w in graph[u].items():
            pair = (w, frozenset(moves[lab]))
            if pair not in seen:
                seen.add(pair)
                queue.append(pair)
    return dict(raw_useful=len(live), equivalent_subsets=len(queue))


def verify(full=False):
    catalogue = json.loads(CENSUS.read_text())
    graphs = json.loads(LANGUAGES.read_text())
    check(catalogue["max_base"] == 56*4**10-43*3**10 and
          catalogue["candidates"] == (catalogue["max_base"]-1)//49, "range")
    for code, key in [("sums", "sums_source"), ("digits", "digits_source")]:
        source = ROOT/f"scripts/period_three_{code}.cpp"
        check(catalogue[key] == sha256(source.read_bytes()).hexdigest(), "source binding")
    result = []
    for hit, data in zip(catalogue["accepting"], graphs, strict=True):
        b = data["base"]
        check(b == hit["base"], "wrong base")
        graph, end, digit, witnesses = local(data)
        width = arithmetic(b, data)
        j, rem = divmod(digit, (b-1)//7)
        check(not rem and hit["distances"] == [width*int(k == j) for k in range(1, 7)],
              "distances")
        result.append(dict(base=b, width=width, digit=digit, equal_only=witnesses,
                           vertices=len(graph), edges=sum(map(len, graph)),
                           **growth(graph, end)))
        if full:
            result[-1].update(compare_raw(hit, graph, end, digit))
            print("checked", b, flush=True)
    check(min(r["base"] for r in result) == 3921, "least base")
    check([(r["base"], r["width"]) for r in result if r["width"] <= 10] == [(9213, 10)],
          "minimum width")
    return dict(counts=dict(Counter(r["kind"] for r in result)), rows=result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--audit", action="store_true", help="also prove raw-language equality")
    args = parser.parse_args()
    result = verify(args.audit)
    if args.audit:
        REPORT.write_text(json.dumps(result, indent=2)+"\n")
    print(len(result["rows"]), "verified languages", result["counts"])
