"""Digit graph for a two-round return in every power-of-two base.

Each edge reads a single facing pair. The active input alternates between
T^R(x) and x. A state is (high, low output, active cut, waiting cut).
In a cut (A,F,a,f) the capitals record the first r carries, earliest first.
The two lower-case entries belong to the last addition.
"""
from __future__ import annotations

from collections import defaultdict
from functools import lru_cache
from itertools import product

from scripts.return_seeds import check


def reflected(t):
    a, f, i, j = t
    return f, a, j, i


def successors(b, state):
    """Direct columns for a small fixed radix. No symbolic bit automaton."""
    h, l, (a, f, i, j), waiting = state
    c = (l-j-f) % b
    for d in (0, 1):
        total = l+b*d-j
        if not 0 <= total <= 2*b-2:
            continue
        for k in (0, 1):
            y = total+k-b*i
            if not 0 <= y < b:
                continue
            for e in range(b):
                q, dst = h+e, 0
                for t in reversed(range(b.bit_length()-1)):
                    out, left = divmod(q+(c >> t & 1), b)
                    if out != (a >> t & 1):
                        break
                    bit, right = divmod(q+(f >> t & 1), b)
                    q = left+right
                    dst = 2*dst+bit
                else:
                    if q == total:
                        yield y, e, waiting, (c, dst, k, d)


def concrete(b):
    """Return the reachable graph trimmed to paths to a central digit."""
    check(b >= 2 and b & (b-1) == 0, "radix")
    start = (b-1, 0, 0, 1)
    queue = [(b-1, 0, start, start)]
    seen, graph, prev = set(queue), {}, defaultdict(list)
    stops = []
    for x in queue:
        graph[x] = list(successors(b, x))
        h, l, active, waiting = x
        if waiting == reflected(waiting) and (l, h, waiting, reflected(active)) in graph[x]:
            stops.append(x)
        for y in graph[x]:
            prev[y].append(x)
            if y not in seen:
                seen.add(y)
                queue.append(y)
    work, live = list(stops), set(stops)
    for x in work:
        for y in prev[x]:
            if y not in live:
                live.add(y)
                work.append(y)
    vertices = [s for s in queue if s in live]
    idx = {s: i for i, s in enumerate(vertices)}
    check(vertices[0] == queue[0], "root")
    return (vertices, [[idx[y] for y in graph[x] if y in live] for x in vertices],
            [idx[x] for x in stops])


def lift(x, b):
    """Lift a base-four template. Only its least significant bit is exceptional."""
    h, l, (a, f, i, j), (w, v, k, z) = x
    def digit(t):
        return t if t < 2 else b-4+t
    return (digit(h), digit(l), (digit(a), digit(f), i, j), (digit(w), digit(v), k, z))


def encode(states, path):
    return ((1, 0)+tuple(states[i][0] for i in path[1::2])
            + tuple(states[i][1] for i in path[2::2][::-1])+(0, 0))


def paths(graph, stops, width):
    todo = [(0,)]
    while todo:
        path = todo.pop()
        if len(path) == width-3:
            if path[-1] in stops:
                yield path
        elif len(path) < width-3:
            todo.extend(path+(y,) for y in reversed(graph[path[-1]]))


def counts(graph, stops, width):
    """Counts for every digit length from zero to width."""
    check(width >= 4, "width")
    v = [int(i in stops) for i in range(len(graph))]
    answer = [0]*4
    for _ in range(4, width+1):
        answer.append(v[0])
        v = [sum(v[j] for j in row) for row in graph]
    return answer


def letters(state, i):
    h, l, (a, f, j, k), (w, v, p, q) = state
    return (j, k, p, q), tuple(x >> i & 1 for x in (h, l, a, f, w, v))


def heads(header):
    """Choose final incoming/outgoing bits and the quotient e, then read low bits first."""
    a, f, w, z = header
    for c, d, e in product((0, 1), (0, 1), (-1, 0, 1)):
        cap = w == z and c == f and d == a
        yield (w, z, c, d), (e-d, a-d, -f, c-f, -e, 1+e, 7), cap


@lru_cache(None)
def admissible(mid, mask, a, d, c, f):
    """Check the two digit ranges without storing the exponent.

    mid is (lower(A)+lower(D)+e+1) divided by 2^t, or -1 if not exact.
    A mask bit selects a possible comparison of the unread C with the
    complement of the unread F. The empty prefixes compare equal.
    """
    allowed = 0
    for s in (-1, 0, 1):
        t = s or c+f-1
        if not mask >> (1+t) & 1:
            continue
        if a != d:
            if mid != 1 or s or (c, f) != (a, d):
                continue
        elif mid == 0 and not (s == 1 or s == 0 and c == f == 1):
            continue
        elif mid == 2 and not (s == -1 or s == 0 and c == f == 0):
            continue
        allowed |= 1 << (1+s)
    m = mid+a+d
    return (m//2 if mid >= 0 and m % 2 == 0 else -1), allowed


@lru_cache(None)
def trans(control, x):
    """Two choices for the low input bit. Every other output bit is forced."""
    i, j, p, q, t, m, mask = control
    h, l, a, f, w, v = x
    p1, c = divmod(p+l-f, 2)
    q1, y = divmod(q+l, 2)
    choices = []
    for e in range(2):
        t1, d = divmod(t+h+e-a, 2)
        m1, g = admissible(m, mask, a, d, c, f)
        if g:
            cap = w == v and y == l and e == h and c == f and d == a
            choices.append(((y, e, w, v, c, d), (i, j, p1, q1, t1, m1, g), cap))
    return tuple(choices)


def final(control):
    i, j, p, q, t, _, mask = control
    return (p, q, t) == (i, j, 0) and bool(mask & 2)


def arc(s, target=None):
    """All truth values for r >= 2. After the low bit the same symbol repeats."""
    head, x = letters(s, 0)
    goal, y = letters(target, 0) if target else (None, None)
    options = frozenset(v for u, v, cap in heads(head) if (cap if target is None else u == goal))
    seen, results = set(), set()
    while True:
        options = frozenset(v for control in options for u, v, cap in trans(control, x)
                            if (cap if target is None else u == y))
        if options in seen:
            break
        seen.add(options)
        x = letters(s, 1)[1]
        y = letters(target, 1)[1] if target else None
        results.add(any(final(v) for control in options for u, v, cap in trans(control, x)
                        if (cap if target is None else u == y)))
    return results


def templates(states):
    """A disjoint union of one-header, one-low-bit, positive-high-bit paths."""
    graph = defaultdict(list)
    for j, s in enumerate(states):
        head, x = letters(s, 0)
        y = letters(s, 1)[1]
        graph[0].append((head, 3*j+1))
        graph[3*j+1].append((x, 3*j+2))
        graph[3*j+2].append((y, 3*j+3))
        graph[3*j+3].append((y, 3*j+3))
    return graph, {3*j+3 for j in range(len(states))}


def trim(graph, ends):
    prev = defaultdict(list)
    for i, row in graph.items():
        for _, v in row:
            prev[v].append(i)
    live, todo = set(ends), list(ends)
    for i in todo:
        for w in prev[i]:
            if w not in live:
                live.add(w)
                todo.append(w)
    return ({i: [(c, j) for c, j in row if j in live]
             for i, row in graph.items() if i in live}, ends)


def post(pair, exclude=()):
    """Exact image of a set of cuts. On the first step discard the templates.
    On subsequent steps separately check there is no legal center in the source.
    """
    graph, ends = pair
    g, out = defaultdict(list), set()
    table, todo = {None: 0}, [None]
    for i, node in enumerate(todo):
        pre, ctrl, whole, banned, pos = node or (0, (), True, tuple(range(len(exclude))), 0)
        if pre in ends and final(ctrl):
            check(exclude or not whole, "extra stop")
            if not banned:
                out.add(i)
        for ch, v in graph.get(pre, ()):
            for a, q, ok in (heads(ch) if i == 0 else trans(ctrl, ch)):
                j = tuple(l for l in banned if letters(exclude[l], max(0, pos-1))[int(pos > 0)] == a)
                new = v, q, whole and ok, j, min(pos+1, 2)
                if new not in table:
                    table[new] = len(todo)
                    todo.append(new)
                g[i].append((a, table[new]))
    return trim(g, out)


def universal(states, graph, stops):
    """Rule out every unlisted edge, terminal and excursion for all r >= 2."""
    check(states[0] == (3, 0, (3, 0, 0, 1), (3, 0, 0, 1)), "initial cut")
    for i, x in enumerate(states):
        check(arc(x) == {i in stops}, "central digit")
        for j, y in enumerate(states):
            check(arc(x, y) == {j in graph[i]}, "edge")
    temp, rows = templates(states), []
    for i in range(5):
        temp = post(temp, states if i == 0 else ())
        rows.append([len(temp[0]), sum(map(len, temp[0].values())), len(temp[1])])
    check(not temp[1], "possible unlisted path")
    return rows
