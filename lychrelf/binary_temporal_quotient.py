"""Fast exact radial transfer and temporal-rotation quotients.

At overflowing phases, defer high carry choices until the complete
temporal digit cycle closes. All choices are expanded before reporting
successors. A rotation quotient uses only rotations fixing the overflow
word; it never replaces a requested temporal period by a smaller one.
"""

from collections import deque
from time import monotonic


def bit_mask(bits):
    return sum(bit << t for t, bit in enumerate(bits))


def deferred_edges(overflow, state, *, leading=False):
    period = len(overflow)
    c, d, k = state
    for first_low in (0, 1):
        for first_high in ((1,) if leading else (0, 1)):
            pending = [(0, first_low, first_high, 0, 0, 0, 0, 0, 0)]
            while pending:
                t, low, high, cc, dd, kk, free, lows, highs = pending.pop()
                if t == period:
                    if (low, high) != (first_low, first_high):
                        continue
                    subset = free
                    while True:
                        yield (cc, dd | subset, kk | subset), lows, highs
                        if not subset:
                            break
                        subset = (subset-1) & free
                    continue
                if leading and high != 1:
                    continue
                pair_sum = low+high
                carry, next_low = divmod(pair_sum+(c >> t & 1), 2)
                next_c = cc | carry << t
                next_lows, next_highs = lows | low << t, highs | high << t
                offset = pair_sum-2*(d >> t & 1)
                if overflow[t]:
                    next_high = k >> t & 1
                    if offset == 0:
                        pending.append((t+1, next_low, next_high, next_c, dd, kk,
                                        free | 1 << t, next_lows, next_highs))
                    elif offset == 1:
                        pending.append((t+1, next_low, next_high, next_c, dd, kk | 1 << t,
                                        free, next_lows, next_highs))
                    elif offset == -1:
                        pending.append((t+1, next_low, next_high, next_c, dd | 1 << t, kk,
                                        free, next_lows, next_highs))
                else:
                    for q in (0, 1):
                        next_high = offset+q
                        if next_high in (0, 1):
                            pending.append((t+1, next_low, next_high, next_c, dd | q << t, kk,
                                            free, next_lows, next_highs))


def symmetry_rotations(overflow):
    word = tuple(overflow)
    return tuple(t for t in range(len(word)) if word[t:]+word[:t] == word)


def canonical_state(state, period, rotations):
    if len(rotations) == 1:
        return state
    full = (1 << period)-1
    return min(tuple(((value >> shift) | (value << (period-shift))) & full for value in state)
               for shift in rotations)


def quotient_graph(overflow, *, state_cap=1000000, time_cap_seconds=30):
    """Return a complete graph or an explicitly retained incomplete frontier.

The state and time caps are checked between complete source expansions;
one entire successor batch can exceed the nominal discovered-state cap.
Compact rows are [c, d, k, longest_depth_or_null, target_indices_or_null].
Null target lists identify discovered but unexpanded states.
"""
    if state_cap < 1 or time_cap_seconds <= 0:
        raise ValueError("positive state and time caps are required")
    start = monotonic()
    word = tuple(overflow)
    period, delta = len(word), bit_mask(word)
    rotations = symmetry_rotations(word)
    canonical = lambda s: canonical_state(s, period, rotations)
    initial = {canonical(s) for s, _, _ in deferred_edges(word, (0, delta, delta), leading=True)}
    seen, pending = set(initial), deque(sorted(initial))
    graph, stop = {}, None
    while pending:
        if len(seen) > state_cap:
            stop = "discovered_state_cap"
            break
        if monotonic()-start > time_cap_seconds:
            stop = "time_cap_between_source_expansions"
            break
        source = pending.popleft()
        graph[source] = sorted({canonical(s) for s, _, _ in deferred_edges(word, source)})
        for target in graph[source]:
            if target not in seen:
                seen.add(target)
                pending.append(target)
    states = sorted(seen)
    index = {s: i for i, s in enumerate(states)}
    targets = [[index[t] for t in graph[s]] if s in graph else None for s in states]
    initials = sorted(index[s] for s in initial)
    depths = None
    cyclic = None
    if not pending:
        indegree = [0]*len(states)
        for outgoing in targets:
            for t in outgoing:
                indegree[t] += 1
        todo = deque(i for i, degree in enumerate(indegree) if not degree)
        depths = [0]*len(states)
        for i in initials:
            depths[i] = 1
        expanded = 0
        while todo:
            source = todo.popleft()
            expanded += 1
            for target in targets[source]:
                depths[target] = max(depths[target], depths[source]+1)
                indegree[target] -= 1
                if not indegree[target]:
                    todo.append(target)
        cyclic = expanded != len(states)
        if cyclic:
            depths = None
    return {
        "period": period, "growth": sum(word), "overflow": word,
        "symmetry_rotations": rotations,
        "status": "incomplete" if pending else "complete_cyclic" if cyclic else "complete_acyclic",
        "initial_states": initials,
        "rows": [[*s, depths[i] if depths is not None else None, targets[i]] for i, s in enumerate(states)],
        "discovered_states": len(states), "expanded_states": len(graph),
        "edges": sum(len(outgoing) for outgoing in targets if outgoing is not None),
        "unexpanded_states": len(pending),
        "maximum_matching_outer_width": max(depths, default=0) if depths is not None else None,
        "state_cap": state_cap, "time_cap_seconds": time_cap_seconds,
        "cap_check_semantics": "Between complete source expansions; one successor batch can overshoot the nominal state or time cap.",
        "stopping_reason": stop, "elapsed_seconds": monotonic()-start,
    }
