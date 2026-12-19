"""Exact folded language of normalized binary waiting two-cycle roots.

The language is a sufficient infinite-wait target, not a classification of
all infinite waits. Its exponentially branching subfamily is proved in
docs/binary-waiting-attractor.md.
"""

from collections import defaultdict, deque

from .binary_output_language import accepts, determinize, encoded_dfa
from .core_return_recurrence import initial_states, inward_edges, odd_center


BLOCKS = ("0011001", "1100001")
PAIR_LOOPS = ((0, 0, 2, 2, 1, 0, 3), (2, 2, 0, 0, 1, 0, 3))


def core_graph():
    """Exhaust the frozen exact two-core-map carry recurrence in base two."""
    starts = sorted(initial_states(2))
    queue = deque(starts)
    seen = set(starts)
    graph = {}
    while queue:
        state = queue.popleft()
        edges = sorted(inward_edges(2, state))
        graph[state] = edges
        for target, _, _, _ in edges:
            if target not in seen:
                seen.add(target)
                queue.append(target)
    assert len(graph) <= 1024
    return starts, graph


def two_cycle_language():
    """Return the complete graph and 7-symbol DFA for normalized roots.

    Pair symbol low+2*high; terminators 4,5,6 mean empty, zero, one.
    Adding the leading one of a waiting middle aligns the core graph's
    staggered pairs with this standard encoding, including both centers.
    """
    starts, graph = core_graph()
    states = sorted(graph)
    ids = {state: index + 2 for index, state in enumerate(states)}
    rows = [defaultdict(set) for _ in range(len(states) + 2)]
    for state in starts:
        if state[0] == 1:
            rows[0][3].add(ids[state])
    for state in states:
        index = ids[state]
        if odd_center(2, state):
            rows[index][4].add(1)
        for target, low, high, even in graph[state]:
            rows[index][low + 2*high].add(ids[target])
            if even:
                rows[index][5 + low].add(1)
    dfa, subsets = determinize(rows, {1}, {0})
    return {
        "core_starts": starts,
        "core_states": [{"state": state, "odd_center": odd_center(2, state),
                         "edges": graph[state]} for state in states],
        "nfa": {"rows": [[sorted(row.get(a, ())) for a in range(7)] for row in rows],
                "starts": [0], "accepting": [1]},
        "dfa": encoded_dfa(dfa),
        "counts": {"core_states": len(graph),
                   "core_edges": sum(map(len, graph.values())),
                   "nfa_states": len(rows), "reachable_subsets": subsets,
                   "dfa_states": len(dfa[0])},
    }


def two_cycle_dfa(padded=False):
    """Return the normalized target, optionally with any number of E pairs."""
    data = two_cycle_language()["dfa"]
    rows = [list(row) for row in data["rows"]]
    if padded:
        rows[data["start"]][2] = data["start"]
    return rows, set(data["accepting"]), data["start"]


def branching_middle(choices):
    """Construct 1 H_1 ... H_r 0 (1010000)^r 1 from binary choices."""
    choices = tuple(choices)
    if any(type(bit) is not int or bit not in (0, 1) for bit in choices):
        raise ValueError("the block choices must be binary integers")
    word = "1" + "".join(BLOCKS[bit] for bit in choices) + "0" + "1010000"*len(choices) + "1"
    return int(word, 2), len(word)


def contains_two_cycle(middle, width, padded=False):
    if (type(middle) is not int or type(width) is not int
            or width < 0 or not 0 <= middle < 1 << width):
        raise ValueError("invalid fixed-width middle")
    return accepts(two_cycle_dfa(padded), middle, width)
