"""Exact finite-block growth potentials and tight local witness walks."""

from collections import defaultdict
from fractions import Fraction

from .exterior_block_lift import block_transition, cyclic_edges


def complete_exterior_graph(base, width):
    states = [(x, y) for x in range(base**width) for y in range(base**(width-1), base**width)]
    edges = [block_transition(base, width, state, carry) for state in states for carry in (0, 1)]
    return states, edges


def minimum_mean(states, edges, sign=1):
    indexes = {state: i for i, state in enumerate(states)}
    indexed = [(indexes[s], indexes[t], sign*d) for s, t, d, _ in edges]
    size, distances = len(states), [[0]*len(states)]
    for _ in range(size):
        row = [10**12]*size
        for source, target, cost in indexed:
            row[target] = min(row[target], distances[-1][source]+cost)
        assert max(row) < 10**12
        distances.append(row)
    return sign*min(max(Fraction(distances[size][v]-distances[k][v], size-k)
                        for k in range(size)) for v in range(size))


def closed_witness(states, edges):
    vertices, edges = cyclic_edges(states, edges)
    if not edges:
        return None
    outgoing = defaultdict(list)
    for edge in sorted(edges):
        outgoing[edge[0]].append(edge)
    state, positions, walk = min(vertices), {}, []
    while state not in positions:
        positions[state] = len(walk)
        edge = outgoing[state][0]
        walk.append(edge)
        state = edge[1]
    return walk[positions[state]:]


def potential_certificate(states, edges, growth_coefficient, step_coefficient):
    indexes = {state: i for i, state in enumerate(states)}
    indexed = [(indexes[s], indexes[t], growth_coefficient*d+step_coefficient)
               for s, t, d, _ in edges]
    values = [0]*len(states)
    for _ in range(len(states)):
        changed = False
        for source, target, cost in indexed:
            if values[target] > values[source]+cost:
                values[target] = values[source]+cost
                changed = True
        if not changed:
            break
    assert all(cost+values[source]-values[target] >= 0 for source, target, cost in indexed)
    tight = [edge for edge in edges
             if growth_coefficient*edge[2]+step_coefficient
             +values[indexes[edge[0]]]-values[indexes[edge[1]]] == 0]
    witness = closed_witness(states, tight)
    assert witness is not None
    return {"growth_coefficient": growth_coefficient, "step_coefficient": step_coefficient,
            "potentials": values, "potential_span": max(values)-min(values),
            "tight_witness": witness}
