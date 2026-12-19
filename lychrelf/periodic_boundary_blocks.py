"""Exact exterior interfaces and center maps for paired periodic interiors.

Unrestricted exterior lifts retain all positive-growth closed walks.
Bulk-interface filtering is applied only to completed widths; filtering
before lifting would incorrectly bound the unknown boundary length.
"""

from collections import defaultdict, deque
from fractions import Fraction
from heapq import heappop, heappush
from math import gcd

from .exterior_block_lift import block_transition, cyclic_edges, reverse_fixed
from .periodic_bulk import is_constant_state


class BoundaryGraphCap(RuntimeError):
    """A finite exploration stopped without implying nonexistence."""


def freeze(value):
    return tuple(map(freeze, value)) if isinstance(value, (list, tuple)) else value


def positive_cycle_core(states, edges):
    """Keep exactly the edges on closed walks containing an overflow.

    After removing cross-SCC edges, weak components coincide with SCCs.
    Every edge in an SCC containing a positive edge has a positive closed
    witness walk, allowing repetitions as needed.
    """
    states, edges = cyclic_edges(states, edges)
    neighbors = defaultdict(list)
    for source, target, _, _ in edges:
        neighbors[source].append(target)
        neighbors[target].append(source)
    component = {}
    for start in sorted(states):
        if start in component:
            continue
        component[start] = start
        pending = [start]
        while pending:
            for target in neighbors[pending.pop()]:
                if target not in component:
                    component[target] = start
                    pending.append(target)
    good = {component[source] for source, _, delta, _ in edges if delta}
    retained = [e for e in edges if component[e[0]] in good]
    return {v for e in retained for v in e[:2]}, sorted(retained)


def initial_joint_graph(base, bulk_edges):
    bulk_edges = [freeze(e) for e in bulk_edges if not is_constant_state(e[0])]
    bulk_states = {v for e in bulk_edges for v in e[:2]}
    _, bulk_edges = positive_cycle_core(bulk_states, bulk_edges)
    outgoing = defaultdict(list)
    for edge in bulk_edges:
        outgoing[edge[0]].append(edge)
    candidates = {(bulk, x, y) for bulk in outgoing for x in range(base) for y in range(1, base)}
    edges = []
    for source in sorted(candidates):
        bulk, x, y = source
        for h in (0, 1):
            _, (x1, y1), delta, _ = block_transition(base, 1, (x, y), h)
            for _, bulk1, bulk_delta, carries in outgoing[bulk]:
                if delta == bulk_delta:
                    target = bulk1, x1, y1
                    edges.append((source, target, delta, (h,)+carries))
    states, edges = positive_cycle_core(candidates, edges)
    return {"base": base, "width": 1, "states": sorted(states), "edges": edges,
            "candidate_states": len(candidates), "retained_states": len(states),
            "retained_edges": len(edges)}


def lift_joint_graph(graph, *, max_candidates=300000):
    base, width = graph["base"], graph["width"]+1
    count = base*base*len(graph["states"])
    if count > max_candidates:
        raise BoundaryGraphCap(f"candidate states {count} exceed cap {max_candidates}")
    old_modulus = base**(width-1)
    candidates = {(bulk, x+u*old_modulus, base*y+v)
                  for bulk, x, y in graph["states"] for u in range(base) for v in range(base)}
    parents = defaultdict(list)
    for source, target, delta, label in graph["edges"]:
        parents[source, delta, label[0]].append((target, label[1:]))
    edges = []
    for source in sorted(candidates):
        bulk, x, y = source
        parent = bulk, x % old_modulus, y//base
        for h in (0, 1):
            _, (x1, y1), delta, _ = block_transition(base, width, (x, y), h)
            projected_h = (x//old_modulus+y % base+h)//base
            projected_digits = x1 % old_modulus, y1//base
            for parent_target, carries in parents[parent, delta, projected_h]:
                if parent_target[1:] != projected_digits:
                    continue
                target = parent_target[0], x1, y1
                if target in candidates:
                    edges.append((source, target, delta, (h,)+carries))
    states, retained = positive_cycle_core(candidates, edges)
    return {"base": base, "width": width, "states": sorted(states), "edges": retained,
            "candidate_states": len(candidates), "candidate_edges": len(edges),
            "retained_states": len(states), "retained_edges": len(retained)}


def bulk_carries_at(base, bulk, outside, depth):
    """Periodic carries entering low bulk and leaving high bulk at depth."""
    low, high = bulk
    sums = tuple(a+b for a, b in zip(low, high))
    size = len(sums)
    c = [outside[0]]
    for pair_sum in sums:
        c.append((pair_sum+c[-1])//base)
    d = [0]*(size+1)
    d[size] = outside[1]
    for i in range(size-1, -1, -1):
        d[i] = (sums[i]+d[i+1])//base
    assert c[-1] == c[0] and d[0] == d[-1]
    return c[depth % size], d[depth % size]


def compatible_interface_edges(graph):
    """All edges satisfying the exact periodic interface, before cycle pruning."""
    base, width = graph["base"], graph["width"]
    modulus = base**width
    edges = []
    for edge in graph["edges"]:
        source, target, delta, label = edge
        bulk, x, y = source
        h, *outside = label
        c_m, d_m = bulk_carries_at(base, bulk, outside, width)
        bottom = x+reverse_fixed(y, base, width)
        top = y+reverse_fixed(x, base, width)+h
        if bottom//modulus != c_m or h != d_m:
            continue
        high1 = target[0][1]
        if delta and top % base != high1[width % len(high1)]:
            continue
        edges.append(edge)
    return edges


def interface_graph(graph):
    """Exact outer-boundary closure against the prescribed periodic words."""
    base, width = graph["base"], graph["width"]
    edges = compatible_interface_edges(graph)
    states = {v for edge in edges for v in edge[:2]}
    states, retained = positive_cycle_core(states, edges)
    return {"base": base, "width": width, "states": sorted(states), "edges": retained,
            "compatible_edges": len(edges), "retained_states": len(states),
            "retained_edges": len(retained)}


def acyclic_interface_ranks(graph):
    """Give integer ranks increasing along every compatible interface edge."""
    edges = compatible_interface_edges(graph)
    states = {v for edge in edges for v in edge[:2]}
    outgoing = defaultdict(set)
    indegree = {v: 0 for v in states}
    for source, target, _, _ in edges:
        if target not in outgoing[source]:
            outgoing[source].add(target)
            indegree[target] += 1
    queue, rank = [], {v: 0 for v in states}
    for state in states:
        if not indegree[state]:
            heappush(queue, state)
    visited = set()
    while queue:
        source = heappop(queue)
        visited.add(source)
        for target in outgoing[source]:
            rank[target] = max(rank[target], rank[source]+1)
            indegree[target] -= 1
            if not indegree[target]:
                heappush(queue, target)
    if visited != states:
        return None
    return rank


def representative_cycles(graph, *, max_cycles=12):
    """Deterministically sample shortest closed walks through positive edges.

    This is a capped cycle sample, not a complete fixed-period decision.
    Exact rotation-equivalent edge sequences are deduplicated.
    """
    outgoing = defaultdict(list)
    for edge in graph["edges"]:
        outgoing[edge[0]].append(edge)
    cycles, seen = [], set()
    for first in graph["edges"]:
        if not first[2]:
            continue
        source, target = first[:2]
        parents, pending = {target: None}, deque([target])
        while pending and source not in parents:
            for edge in outgoing[pending.popleft()]:
                if edge[1] not in parents:
                    parents[edge[1]] = edge
                    pending.append(edge[1])
        if source not in parents:
            continue
        path, state = [], source
        while parents[state] is not None:
            edge = parents[state]
            path.append(edge)
            state = edge[0]
        path = (first,)+tuple(reversed(path))
        key = min(path[i:]+path[:i] for i in range(len(path)))
        if key not in seen:
            seen.add(key)
            cycles.append(path)
        if len(cycles) >= max_cycles:
            break
    return cycles


def center_step(base, boundary_width, edge, value, center_width):
    """Exact middle-word transition, or None if its outgoing carry fails."""
    source, target, delta, label = edge
    a, carry_out = bulk_carries_at(base, source[0], label[1:], boundary_width)
    modulus = base**center_width
    total = value+reverse_fixed(value, base, center_width)+a
    if total//modulus != carry_out:
        return None
    result = total % modulus
    if delta:
        high1 = target[0][1]
        result += high1[boundary_width % len(high1)]*modulus
    return result, center_width+delta


def bulk_words(state, boundary_width):
    low, high = state[0]
    size = len(low)
    high_word = tuple(high[(boundary_width+i) % size] for i in range(size))
    low_word = tuple(low[(boundary_width+i) % size] for i in range(size))[::-1]
    return high_word, low_word


def word_value(digits, base):
    result = 0
    for digit in digits:
        result = result*base+digit
    return result


def center_return_test(base, boundary_width, cycle, value, width):
    """Test the least cycle repetition whose growth fits both repeated words."""
    period = len(cycle[0][0][0][0])
    growth = sum(edge[2] for edge in cycle)
    if growth <= 0:
        raise ValueError("the selected boundary cycle must have positive growth")
    repeats = 2*period//gcd(growth, 2*period)
    parameter_growth = repeats*growth//(2*period)
    original = value
    current_width = width
    for index, edge in enumerate(cycle*repeats):
        result = center_step(base, boundary_width, edge, value, current_width)
        if result is None:
            return {"status": "center_carry_rejected", "failed_step": index,
                    "cycle_repetitions": repeats, "parameter_growth": parameter_growth}
        value, current_width = result
    high_word, low_word = bulk_words(cycle[0][0], boundary_width)
    outer_digits = period*parameter_growth
    expected = (word_value(high_word*parameter_growth, base)*base**(width+outer_digits)
                +original*base**outer_digits+word_value(low_word*parameter_growth, base))
    return {"status": "exact_center_return" if value == expected else "center_return_mismatch",
            "cycle_repetitions": repeats, "parameter_growth": parameter_growth,
            "actual_center": value, "expected_center": expected, "final_width": current_width}


def family_coefficients(base, boundary_width, state, center, center_width):
    high_word, low_word = bulk_words(state, boundary_width)
    denominator = base**len(high_word)-1
    alpha = Fraction(word_value(high_word, base), denominator)
    beta = Fraction(word_value(low_word, base), denominator)
    _, x, y = state
    return ((y+alpha)*base**(center_width+boundary_width),
            (center-alpha*base**center_width+beta)*base**boundary_width,
            x-beta*base**boundary_width)
