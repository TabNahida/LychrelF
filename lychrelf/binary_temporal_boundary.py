"""Exact radial transfer for a fixed temporal binary overflow word.

All masks use bit t for temporal phase t. A radial state is (c, d, k):
carries entering low columns, carries leaving high columns, and the
already prescribed next-phase high digit at overflowing phases only.
"""

from collections import deque
from heapq import heappop, heappush
from itertools import combinations


def mask(bits):
    return sum(bit << index for index, bit in enumerate(bits))


def overflow_necklaces(period, growth):
    """All binary endpoint-compatible overflow necklaces of given weight."""
    if period < 2 or period % 2 or not period//2 <= growth <= period:
        return ()
    words = set()
    for extras in combinations(range(0, period, 2), growth-period//2):
        word = tuple(int(t % 2 == 1 or t in extras) for t in range(period))
        words.add(min(word[t:]+word[:t] for t in range(period)))
    return tuple(sorted(words))


def radial_edges(overflow, state, *, leading=False):
    """Enumerate every (target_state, low_digit_mask, high_digit_mask).

The temporal recurrence is traversed around its four possible digit
pairs. This enforces temporal closure exactly, without a radial cutoff.
The first radial layer additionally requires every high digit to be one.
"""
    period = len(overflow)
    if not period or any(bit not in (0, 1) for bit in overflow):
        raise ValueError("a nonempty binary overflow word is required")
    if any(not isinstance(value, int) or not 0 <= value < 1 << period for value in state):
        raise ValueError("three masks within the temporal period are required")
    c, d, k = state
    if k & ~mask(overflow):
        raise ValueError("shift memory is used only at overflowing phases")
    answer = []
    for first_low in (0, 1):
        for first_high in ((1,) if leading else (0, 1)):
            stack = [(0, first_low, first_high, 0, 0, 0, 0, 0)]
            while stack:
                t, low, high, next_c, next_d, next_k, lows, highs = stack.pop()
                if t == period:
                    if (low, high) == (first_low, first_high):
                        answer.append(((next_c, next_d, next_k), lows, highs))
                    continue
                if leading and high != 1:
                    continue
                pair_sum = low+high
                carry_out, next_low = divmod(pair_sum+(c >> t & 1), 2)
                for carry_in in (0, 1):
                    high_output = pair_sum+carry_in-2*(d >> t & 1)
                    if high_output not in (0, 1):
                        continue
                    next_high = (k >> t & 1) if overflow[t] else high_output
                    following_k = next_k | (high_output << t) if overflow[t] else next_k
                    stack.append((t+1, next_low, next_high,
                                  next_c | carry_out << t,
                                  next_d | carry_in << t, following_k,
                                  lows | low << t, highs | high << t))
    return sorted(answer)


def complete_radial_graph(overflow, *, state_cap=100000):
    """Close every reachable radial state, or fail explicitly at the cap."""
    if state_cap < 1:
        raise ValueError("a positive reachable-state cap is required")
    overflow = tuple(overflow)
    delta = mask(overflow)
    initial = radial_edges(overflow, (0, delta, delta), leading=True)
    reached = {state for state, _, _ in initial}
    if len(reached) > state_cap:
        raise RuntimeError(f"radial initialization exceeds state cap {state_cap}")
    pending = deque(sorted(reached))
    graph = {}
    while pending:
        state = pending.popleft()
        graph[state] = radial_edges(overflow, state)
        for target, _, _ in graph[state]:
            if target not in reached:
                reached.add(target)
                if len(reached) > state_cap:
                    raise RuntimeError(f"radial graph exceeds state cap {state_cap}")
                pending.append(target)
    states = sorted(reached)
    index = {state: i for i, state in enumerate(states)}
    rows = [{"state": state,
             "edges": [(index[target], low, high) for target, low, high in graph[state]]}
            for state in states]
    initials = [(index[state], low, high) for state, low, high in initial]
    ranks = acyclic_depths(rows, initials)
    result = {"period": len(overflow), "growth": sum(overflow), "overflow": overflow,
            "state_cap": state_cap, "complete": True, "states": rows,
            "initial_edges": initials, "reachable_states": len(rows),
            "reachable_edges": sum(len(row["edges"]) for row in rows),
            "acyclic": ranks is not None, "maximum_matching_outer_width":
            max(ranks, default=0) if ranks is not None else None, "ranks": ranks}
    if ranks:
        result["maximum_width_witness"] = maximum_width_witness(rows, initials, ranks, len(overflow))
    return result


def acyclic_depths(rows, initial_edges):
    """Longest radial depths, or None when the complete graph has a cycle."""
    indegree = [0]*len(rows)
    for row in rows:
        for target, _, _ in row["edges"]:
            indegree[target] += 1
    pending = []
    for i, degree in enumerate(indegree):
        if degree == 0:
            heappush(pending, i)
    depth = [0]*len(rows)
    for i, _, _ in initial_edges:
        depth[i] = 1
    expanded = 0
    while pending:
        source = heappop(pending)
        expanded += 1
        for target, _, _ in rows[source]["edges"]:
            depth[target] = max(depth[target], depth[source]+1)
            indegree[target] -= 1
            if indegree[target] == 0:
                heappush(pending, target)
    return depth if expanded == len(rows) else None


def maximum_width_witness(rows, initial_edges, depths, period):
    """An exact finite exterior cycle attaining the radial depth bound."""
    terminal = depths.index(max(depths))
    cursor = terminal
    labels = []
    while depths[cursor] > 1:
        source, low, high = next((source, low, high)
                                 for source, row in enumerate(rows)
                                 for target, low, high in row["edges"]
                                 if target == cursor and depths[source]+1 == depths[cursor])
        labels.append((low, high))
        cursor = source
    _, low, high = next(edge for edge in initial_edges if edge[0] == cursor)
    labels.append((low, high))
    labels.reverse()
    width = len(labels)
    d = rows[terminal]["state"][1]
    phases = [(sum((low >> t & 1) << j for j, (low, _) in enumerate(labels)),
               sum((high >> t & 1) << (width-1-j) for j, (_, high) in enumerate(labels)),
               d >> t & 1) for t in range(period)]
    return {"width": width, "phases_low_high_incoming_carry": phases,
            "scope": "Exact exterior block cycle only; no middle or full integer orbit is asserted."}
