"""Carry-certified stationary radial buffers for compressed core plateaus.

A buffer proves arbitrarily long finite continuations as its width grows.
It does not certify an infinite orbit of one finite word.
"""
from collections import deque
from .binary_overflow_schedule import component_certificate


def transitions(base, state, pair_sum):
    """Emit (output pair sum, next state) for every legal pair of columns."""
    low_z, high_z, low_f, high_f, pending = state
    next_low_z, digit_z = divmod(pair_sum+low_z, base)
    result = []
    for next_high_z in (0, 1):
        opposite_z = pair_sum+next_high_z-base*high_z
        if not 0 <= opposite_z < base:
            continue
        total = digit_z+opposite_z
        next_low_f, digit_f = divmod(total+low_f, base)
        for next_high_f in (0, 1):
            opposite_f = total+next_high_f-base*high_f
            if 0 <= opposite_f < base:
                result.append((digit_f+pending,
                               (next_low_z, next_high_z, next_low_f,
                                next_high_f, opposite_f)))
    return result


def fixed_graph(base):
    """Complete reachable relation requiring emitted sum = consumed sum."""
    states = [(1, 0, 0, carry, carry) for carry in (0, 1)]
    index = {state: i for i, state in enumerate(states)}
    edges = []
    for state in states:
        for symbol in range(2*base-1):
            for output, target in transitions(base, state, symbol):
                if output != symbol:
                    continue
                if target not in index:
                    index[target] = len(states)
                    states.append(target)
                edges.append((index[state], index[target], symbol))
    components, ranks, retained, _ = component_certificate(
        len(states), [(a, z) for a, z, _ in edges])
    return {'base': base, 'states': states, 'starts': [0, 1], 'edges': edges,
            'components': components, 'component_ranks': ranks,
            'cyclic_vertices': retained}


def shortest_root_return(graph):
    """Choose a shortest nonempty loop through terminal-carry-one root."""
    outgoing = [[] for _ in graph['states']]
    for source, target, symbol in graph['edges']:
        outgoing[source].append((symbol, target))
    queue, seen = deque([(1, ())]), {1}
    while queue:
        state, word = queue.popleft()
        for symbol, target in sorted(outgoing[state]):
            if target == 1:
                return word+(symbol,)
            if target not in seen:
                seen.add(target)
                queue.append((target, word+(symbol,)))
    return None


def buffer_graph(base, pattern):
    """Full relation on periodic input, including all incorrect output guesses."""
    states = [(0, (1, 0, 0, carry, carry)) for carry in (0, 1)]
    index = {state: i for i, state in enumerate(states)}
    edges = []
    for phase, state in states:
        for output, target in transitions(base, state, pattern[phase]):
            key = ((phase+1) % len(pattern), target)
            if key not in index:
                index[key] = len(states)
                states.append(key)
            edges.append((index[phase, state], index[key], output))
    outgoing = {source for source, _, _ in edges}
    bad = [i for i, (source, _, output) in enumerate(edges)
           if output != pattern[states[source][0]]]
    assert all(edges[i][1] not in outgoing for i in bad)
    assert 0 <= pattern[0] <= base-2
    return {'base': base, 'pattern': pattern, 'states': states, 'starts': [0, 1],
            'edges': edges, 'incorrect_output_edges': bad,
            'incorrect_outputs_have_no_next_input_edge': True,
            'prefix_pairs_lost_per_map': 1}


def seed(base, pattern, pairs, center=(0,)):
    """Return a literal low-first digit word realizing the specified prefix."""
    if (type(base) is not int or base < 2 or type(pairs) is not int or pairs < 1
            or not pattern or any(type(s) is not int or not 0 <= s <= 2*base-2 for s in pattern)
            or any(type(d) is not int or not 0 <= d < base for d in center)):
        raise ValueError('valid base, nonempty radial pattern, positive pairs, and legal center required')
    sums = [pattern[i % len(pattern)] for i in range(pairs)]
    low = [min(s, base-1) for s in sums]
    high = [s-min(s, base-1) for s in sums]
    return low+list(center)+high[::-1]


def build_certificate():
    fixed = [fixed_graph(base) for base in range(3, 37)]
    buffers = []
    for graph in fixed:
        pattern = shortest_root_return(graph)
        if pattern is not None:
            buffers.append(buffer_graph(graph['base'], pattern))
        else:
            assert not graph['cyclic_vertices']
    return {'schema': 'stationary-plateau-buffers-v1', 'fixed_graphs': fixed,
            'buffer_graphs': buffers, 'unbounded_finite_plateau_bases': [b['base'] for b in buffers],
            'one_fixed_finite_seed_infinite_survival_asserted': False,
            'ordinary_lychrel_existence_asserted': False}
