"""Local exterior obstructions independent of total boundary width.

Only overflow labels are synchronized with the periodic bulk. No claim
that the chosen exterior block already reaches that bulk is imposed.
"""

from collections import defaultdict, deque

from .exterior_block_lift import block_transition, cyclic_edges
from .periodic_boundary_blocks import freeze, positive_cycle_core
from .periodic_bulk import is_constant_state


def positive_bulk_components(bulk_edges):
    edges = [freeze(e) for e in bulk_edges if not is_constant_state(e[0])]
    states = {v for edge in edges for v in edge[:2]}
    states, edges = positive_cycle_core(states, edges)
    neighbors = defaultdict(set)
    for source, target, _, _ in edges:
        neighbors[source].add(target)
        neighbors[target].add(source)
    seen, components = set(), []
    for source in sorted(states):
        if source in seen:
            continue
        component, pending = {source}, [source]
        seen.add(source)
        while pending:
            for target in neighbors[pending.pop()]:
                if target not in seen:
                    seen.add(target)
                    component.add(target)
                    pending.append(target)
        components.append({"states": sorted(component),
                           "edges": [e for e in edges if e[0] in component]})
    return components


def exterior_layers(base, maximum_width):
    states = {(x, y) for x in range(base) for y in range(1, base)}
    edges = [block_transition(base, 1, state, carry)
             for state in sorted(states) for carry in (0, 1)]
    states, edges = cyclic_edges(states, edges)
    layers = [{"width": 1, "states": sorted(states), "edges": sorted(edges)}]
    for width in range(2, maximum_width+1):
        old_modulus = base**(width-1)
        candidates = {(x+a*old_modulus, base*y+z)
                      for x, y in states for a in range(base) for z in range(base)}
        parent_edges = set(edges)
        edges = []
        for source in sorted(candidates):
            x, y = source
            for carry in (0, 1):
                edge = block_transition(base, width, source, carry)
                _, target, overflow, _ = edge
                projected = ((x % old_modulus, y//base),
                             (target[0] % old_modulus, target[1]//base),
                             overflow, (x//old_modulus+y % base+carry)//base)
                if target in candidates and projected in parent_edges:
                    edges.append(edge)
        states, edges = cyclic_edges(candidates, edges)
        layers.append({"width": width, "states": sorted(states), "edges": sorted(edges)})
    return layers


def product_edges(component, exterior):
    """Index all pairs as bulk_index * exterior_count + exterior_index."""
    bulk_indexes = {v: i for i, v in enumerate(component["states"])}
    exterior_indexes = {v: i for i, v in enumerate(exterior["states"])}
    count = len(exterior_indexes)
    by_overflow = defaultdict(list)
    for source, target, overflow, _ in exterior["edges"]:
        by_overflow[overflow].append((exterior_indexes[source], exterior_indexes[target]))
    # Distinct carry labels do not affect reachability or a rank inequality.
    return sorted({(bulk_indexes[source]*count+x, bulk_indexes[target]*count+y, overflow)
                   for source, target, overflow, _ in component["edges"]
                   for x, y in by_overflow[overflow]})


def increasing_ranks(count, edges):
    """Return longest-path ranks, or None if the finite graph has a cycle."""
    outgoing = [set() for _ in range(count)]
    indegree = [0]*count
    for source, target, *_ in edges:
        if target not in outgoing[source]:
            outgoing[source].add(target)
            indegree[target] += 1
    pending = deque(i for i, degree in enumerate(indegree) if not degree)
    ranks, visited = [0]*count, 0
    while pending:
        source = pending.popleft()
        visited += 1
        for target in sorted(outgoing[source]):
            ranks[target] = max(ranks[target], ranks[source]+1)
            indegree[target] -= 1
            if not indegree[target]:
                pending.append(target)
    return ranks if visited == count else None


def alternating_exterior_graph(base, width):
    """Complete local graph with phase equal to the required overflow bit."""
    modulus, high_minimum = base**width, base**(width-1)
    states = [(phase, x, y) for phase in (0, 1) for x in range(modulus)
              for y in range(high_minimum, modulus)]
    indexes = {v: i for i, v in enumerate(states)}
    edges = set()
    for index, (phase, x, y) in enumerate(states):
        for carry in (0, 1):
            _, (x1, y1), overflow, _ = block_transition(base, width, (x, y), carry)
            if overflow == phase:
                edges.add((index, indexes[1-phase, x1, y1], overflow))
    return states, sorted(edges)
