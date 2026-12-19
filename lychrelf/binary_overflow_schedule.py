"""Complete local lifts for a fixed binary overflow schedule.

Temporal block values may have any period multiple of the schedule, or
follow an arbitrary infinite path. No exact temporal-period filter is used.
"""

from collections import deque
from itertools import product
from time import monotonic

from .exterior_block_lift import block_transition


def primitive_schedules(maximum_period):
    """Canonical primitive nonalternating schedules allowed by endpoint parity."""
    if maximum_period < 1:
        raise ValueError("a positive maximum period is required")
    result = {(1,)}
    for period in range(2, maximum_period+1, 2):
        for optional in product((0, 1), repeat=period//2):
            if not any(optional):
                continue
            word = tuple(digit for bit in optional for digit in (bit, 1))
            if any(word == word[:d]*(period//d)
                   for d in range(1, period) if period % d == 0):
                continue
            result.add(min(word[d:]+word[:d] for d in range(period)))
    return sorted(result, key=lambda word: (len(word), word))


def component_certificate(count, edges):
    """Return SCC membership and a strict rank on the condensation graph."""
    outgoing, incoming = [[] for _ in range(count)], [[] for _ in range(count)]
    for source, target, *_ in edges:
        outgoing[source].append(target)
        incoming[target].append(source)
    seen, order = set(), []
    for start in range(count):
        if start in seen:
            continue
        seen.add(start)
        pending = [(start, iter(outgoing[start]))]
        while pending:
            source, choices = pending[-1]
            target = next(choices, None)
            if target is None:
                order.append(source)
                pending.pop()
            elif target not in seen:
                seen.add(target)
                pending.append((target, iter(outgoing[target])))
    membership = [-1]*count
    components = []
    for start in reversed(order):
        if membership[start] != -1:
            continue
        index = len(components)
        membership[start] = index
        pending, component = [start], []
        while pending:
            source = pending.pop()
            component.append(source)
            for target in incoming[source]:
                if membership[target] == -1:
                    membership[target] = index
                    pending.append(target)
        components.append(sorted(component))
    condensed = [set() for _ in components]
    indegree = [0]*len(components)
    for source, target, *_ in edges:
        a, b = membership[source], membership[target]
        if a != b and b not in condensed[a]:
            condensed[a].add(b)
            indegree[b] += 1
    ready = deque(i for i, degree in enumerate(indegree) if not degree)
    ranks = [0]*len(components)
    while ready:
        source = ready.popleft()
        for target in condensed[source]:
            ranks[target] = max(ranks[target], ranks[source]+1)
            indegree[target] -= 1
            if not indegree[target]:
                ready.append(target)
    assert not any(indegree)
    retained_edges = [edge for edge in edges if membership[edge[0]] == membership[edge[1]]]
    retained = sorted({vertex for edge in retained_edges for vertex in edge[:2]})
    return components, ranks, retained, retained_edges


def schedule_lifts(schedule, *, maximum_width=40, candidate_cap=100000,
                   time_cap_seconds=30):
    """Preserve every recurrent local path, with explicit finite caps."""
    word = tuple(schedule)
    if not word or any(bit not in (0, 1) for bit in word):
        raise ValueError("a nonempty bit schedule is required")
    if maximum_width < 1 or candidate_cap < 1 or time_cap_seconds <= 0:
        raise ValueError("positive width, candidate, and time caps are required")
    start, period = monotonic(), len(word)
    previous_states, previous_edges = [], []
    layers, status, frontier = [], "width_cap", None
    for width in range(1, maximum_width+1):
        if width == 1:
            candidates = [(phase, low, 1) for phase in range(period) for low in (0, 1)]
        else:
            modulus = 1 << (width-1)
            candidates = sorted((phase, low+a*modulus, 2*high+z)
                                for phase, low, high in previous_states
                                for a in (0, 1) for z in (0, 1))
        frontier = {"width": width, "candidate_states": len(candidates)}
        if len(candidates) > candidate_cap:
            status = "candidate_cap"
            break
        if monotonic()-start > time_cap_seconds:
            status = "time_cap_between_complete_layers"
            break
        index = {state: i for i, state in enumerate(candidates)}
        parent = set(previous_edges)
        edges = []
        for source, (phase, low, high) in enumerate(candidates):
            for carry in (0, 1):
                _, (next_low, next_high), overflow, _ = block_transition(
                    2, width, (low, high), carry)
                target = ((phase+1) % period, next_low, next_high)
                if overflow != word[phase] or target not in index:
                    continue
                if width > 1:
                    projected = ((phase, low % modulus, high//2),
                                 ((phase+1) % period, next_low % modulus, next_high//2),
                                 overflow, (low//modulus+high % 2+carry)//2)
                    if projected not in parent:
                        continue
                edges.append((source, index[target], overflow, carry))
        components, ranks, retained, kept = component_certificate(len(candidates), edges)
        layers.append({"width": width, "states": candidates, "edges": edges,
                       "components": components, "component_ranks": ranks,
                       "retained_indices": retained})
        previous_states = [candidates[i] for i in retained]
        previous_edges = [(candidates[s], candidates[t], delta, carry)
                          for s, t, delta, carry in kept]
        if not previous_states:
            status, frontier = "empty_recurrent_core", None
            break
    if status == "width_cap":
        frontier = {"width": maximum_width+1, "candidate_states": 4*len(previous_states)}
    return {"overflow": word, "schedule_period": period, "status": status,
            "maximum_width": maximum_width, "candidate_cap": candidate_cap,
            "time_cap_seconds": time_cap_seconds,
            "cap_check_semantics": "Before each complete layer; a layer may exceed the time cap.",
            "unexpanded_frontier": frontier if status != "empty_recurrent_core" else None,
            "layers": layers, "elapsed_seconds": monotonic()-start}
