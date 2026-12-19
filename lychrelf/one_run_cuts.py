"""All-width one-run searches with deferred high carries at overflows.

See docs/base13-one-run.md. A cut stores (low carry, high carry) at
nonoverflows and (low carry, buffered digit minus high carry) at
overflows. Entries are indexed by the phase *producing* the buffer.
The empty tuple denotes the canonical outer boundary, used only once.
"""

from collections import defaultdict
from itertools import combinations


def one_run_base_bound(period, growth, width, *, denominator=None):
    """Finite base bound at a common stable cut. See docs/one-run-base-bound.md.

    denominator is the reduced denominator of the periodic digit divided by
    b-1. Omitting it gives a bound valid simultaneously for all middle digits.
    """
    if (any(type(n) is not int for n in (period, growth, width))
            or not 0 < growth < period or width < 1):
        raise ValueError("need 0 < growth < period and positive width")
    largest = 2**period - 1
    m = largest if denominator is None else denominator
    if type(m) is not int or m <= 1 or largest % m:
        raise ValueError("denominator must divide 2**period-1 and exceed one")
    factor = 2**(period-growth)
    det, rate = factor-1, growth*factor
    majorant = rate**width + (rate+det)*((rate**width-det**width)//(rate-det))
    return m*majorant + (m-1)*det**width


def necklaces(period, growth):
    """One rotation per overflow word, anchored just after an overflow."""
    if not 0 < growth <= period:
        raise ValueError("require 0 < growth <= period")
    for places in combinations(range(period - 1), growth - 1):
        word = tuple(int(i in places) for i in range(period - 1)) + (1,)
        if all(word[::-1] >= (word[i:] + word[:i])[::-1] for i in range(1, period)):
            yield word


def bulk_cut(base, overflow, digit):
    """The terminal cut for a specified nonextreme initial bulk digit."""
    result = []
    d = digit
    for bit in overflow:
        if not 1 <= d <= base - 2 or 2*d == base - 1:
            raise ValueError("bulk must stay nonextreme")
        carry, remainder = divmod(2*d, base)
        result.append((carry, remainder if bit else carry))
        d = remainder + carry
    if d != digit:
        raise ValueError("bulk does not close")
    return tuple(result)


def cut_edges(base, overflow, state):
    """Yield (next cut, low digits, high digits), in input phase order.

    Propagate the sum of the opposite digits around the time cycle.
    Record each emitted pair at its destination phase. The two digits
    always come from the same radial depth, even after an overflow.
    """
    period = len(overflow)
    if not period or overflow[-1] != 1 or (state and len(state) != period):
        raise ValueError("inconsistent period or missing final overflow")
    outer = not state
    low, high, target = [0]*period, [0]*period, [None]*period

    def advance(i, pair):
        if i == period:
            if pair == initial:
                yield tuple(target), tuple(low), tuple(high)
            return
        c, value = (0, 0) if outer else state[i]
        carry, x = divmod(pair + c, base)
        dest = (i + 1) % period
        low[dest] = x
        if overflow[i]:
            # At depth zero the inserted leading digit is exactly one.
            # Defer the next high carry until the next radial layer.
            for h in ((1,) if outer else (0, 1)):
                z = pair - base*h
                y = 1 if outer else value + h
                if -1 <= z < base and 0 <= y < base:
                    target[i] = (carry, z)
                    high[dest] = y
                    yield from advance(i+1, x+y)
        else:
            for incoming in (0, 1):
                y = pair + incoming - base*value
                if int(outer) <= y < base:
                    target[i] = (carry, incoming)
                    high[dest] = y
                    yield from advance(i+1, x+y)

    # At the outer boundary phase zero has high digit one.
    for initial in (range(1, base+1) if outer else range(2*base-1)):
        yield from advance(0, initial)


def useful_graph(base, overflow, digits):
    """Exhaust the unmarked graph and retain all paths to any bulk cut.

    This is for small complete searches. A positive path still needs
    a separate nonpalindrome check. No cap or truncation is applied.
    """
    targets = {bulk_cut(base, overflow, digit): digit for digit in digits}
    nodes = [()]
    index = {(): 0}
    edges = []
    parents = defaultdict(list)
    for source, state in enumerate(nodes):
        for target, low, high in cut_edges(base, overflow, state):
            if target not in index:
                index[target] = len(nodes)
                nodes.append(target)
            dest = index[target]
            parents[dest].append(source)
            edges.append((source, dest, low, high))
    ends = {index[t]: d for t, d in targets.items() if t in index}
    queue = list(ends)
    live = set(queue)
    for dest in queue:
        for source in parents[dest]:
            if source not in live:
                live.add(source)
                queue.append(source)
    graph = {i: [] for i in sorted(live)}
    for source, dest, low, high in edges:
        if dest in live:
            graph[source].append((dest, low, high))
    counts = dict(vertices=len(nodes), edges=len(edges),
                  useful_vertices=len(live), useful_edges=sum(map(len, graph.values())))
    return counts, graph, ends


def contract_paths(graph, ends):
    """Contract exactly the nonterminal vertices of indegree/outdegree one."""
    incoming = defaultdict(int)
    for edges in graph.values():
        for dest, _, _ in edges:
            incoming[dest] += 1
    junctions = {v for v in graph if v == 0 or v in ends or
                 incoming[v] != 1 or len(graph[v]) != 1}
    for source in sorted(junctions):
        for dest, low, high in graph[source]:
            path = [(low, high)]
            while dest not in junctions:
                dest, low, high = graph[dest][0]
                path.append((low, high))
            yield source, dest, path
