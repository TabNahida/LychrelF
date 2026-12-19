"""Dyadic two-height coordinates for arbitrary fixed inverse-Q depth.

Bounds are uniform in the base and polynomial in spatial width at fixed
temporal depth. They do not bound temporal depth or imply termination.
"""
from collections import defaultdict
from math import comb

from .auxiliary_stationary_rays import root_cycle
from .odd_repeated_preimage_strips import second_predecessor_graph, inverse_edges
from .odd_live_preimage_strips import aligned_second_predecessor_graph

ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))


def normalized(carry):
    return carry[4]+carry[2]-carry[3]


def coefficients(reference, old, following):
    c, d, _, _, _ = reference['state']
    dd = reference['target_state'][1]
    a, high, _, f, _ = old
    A, D, E, _, _ = following
    return A+high+f-d-1, c+dd+1-d-a-D-E


def height_bounds(base, depth, phase):
    """Exact polynomial majorants, with sharper initial data when available."""
    if depth < 2 or phase < 0:
        raise ValueError('depth at least two and a nonnegative phase are required')
    if depth == 2:
        return 1, 0
    first_h, first_k = (7, 7) if base == 5 else (3, 0) if base % 4 == 1 else (5, 4)
    leading = comb(phase+depth-3, depth-2)
    h, k = first_h*leading, first_k*leading
    for stage in range(4, depth+1):
        factor = comb(phase+depth-stage, depth-stage+1)
        h += 3*2**(stage-2)*factor
        k += 7*2**(stage-3)*factor
    return h, k


def phase_bound(base, depth, phase, avoid=False):
    initial = 192 if base == 5 else 40 if base % 4 == 1 else 160
    bound = initial*(2 if avoid else 1)
    for stage in range(3, depth+1):
        h, k = height_bounds(base, stage, phase)
        bound *= 16*(2*h+1)*(2*k+1)*(2 if avoid else 1)
    return bound


def lower_data(state, depth):
    if depth == 2:
        height, _, carry, _ = state
        return carry, height, 0
    _, carry, h, k, _ = state
    return carry, h, k


def live_layers(graph):
    live = [set() for _ in graph['layers']]
    live[-1] = set(graph['accepting'])
    for phase in range(len(graph['edges'])-1, -1, -1):
        live[phase] = {edge[0] for edge in graph['edges'][phase] if edge[-1] in live[phase+1]}
    return live


def lift_coordinates(base, depth, reference, lower_old, lower_new, current_h, current_k):
    old, _, _ = lower_data(lower_old, depth-1)
    following, previous_h, previous_k = lower_data(lower_new, depth-1)
    target = reference['target_state']
    r = target[4]+target[1]-target[0]
    scale, modulus, half = 2**(depth-3), base+1, base//2
    numerator = scale*(normalized(following)-r)-half*previous_h-previous_k
    assert numerator % (scale*modulus) == 0
    lift_parity = numerator//(scale*modulus) % 2
    x, y = coefficients(reference, old, following)
    h = previous_h+2*scale*(x+lift_parity)-current_h
    k = previous_k+scale*(x+y+2*lift_parity)-current_k
    return h, k, lift_parity


def lift_graph(base, depth, old, avoid=False):
    """An exact new inverse product with the two integer coordinates retained."""
    walk = root_cycle(base)
    live = live_layers(old)
    layers = [sorted((index, carry, 0, 0, False) for index in live[0] for carry in ROOTS)]
    edges, odd_lift_edges = [], 0
    for phase, old_edges in enumerate(old['edges']):
        allowed = defaultdict(set)
        for source, output, _, target in old_edges:
            if target in live[phase+1]:
                allowed[source].add((output, target))
        records, targets = set(), set()
        reference = walk[phase]
        target_ref = reference['target_state']
        r = target_ref[4]+target_ref[1]-target_ref[0]
        bound_h, bound_k = height_bounds(base, depth, phase+1)
        for source, (old_index, carry, h, k, changed) in enumerate(layers[-1]):
            for output, old_target in allowed[old_index]:
                old_state, old_next = old['layers'][phase][old_index], old['layers'][phase+1][old_target]
                next_h, next_k, parity = lift_coordinates(base, depth, reference, old_state, old_next, h, k)
                old_carry, _, _ = lower_data(old_state, depth-1)
                next_carry, _, _ = lower_data(old_next, depth-1)
                x, y = coefficients(reference, old_carry, next_carry)
                assert 2*(output-reference['input_symbol']) == normalized(next_carry)-r+base*x+y
                for symbol, target in inverse_edges(base, carry, output):
                    assert abs(next_h) <= bound_h and abs(next_k) <= bound_k
                    scale = 2**(depth-2)
                    assert (scale*(normalized(target)-r)-(base//2)*next_h-next_k) % (scale*(base+1)) == 0
                    key = (old_target, target, next_h, next_k,
                           bool(avoid and (changed or output != old['pattern'][phase])))
                    records.add((source, symbol, output, key))
                    targets.add(key)
                    odd_lift_edges += int(parity)
        following = sorted(targets)
        indices = {state: i for i, state in enumerate(following)}
        edges.append(sorted((source, symbol, output, indices[target])
                            for source, symbol, output, target in records))
        layers.append(following)
        assert len(following) <= phase_bound(base, depth, phase+1, avoid)
    accepted = set(old['accepting'])
    return {'base': base, 'depth': depth, 'avoid': avoid, 'pattern': old['pattern'],
            'layers': layers, 'edges': edges,
            'accepting': [i for i, (old_index, _, _, _, changed) in enumerate(layers[-1])
                          if old_index in accepted and (changed or not avoid)],
            'odd_lift_edge_occurrences': odd_lift_edges}


def build_chain(base, maximum_depth, avoid=False):
    graph = (second_predecessor_graph(base, avoid) if base == 5
             else aligned_second_predecessor_graph(base, avoid))
    walk = root_cycle(base)
    if base > 5 and base % 4 == 1:
        for phase, layer in enumerate(graph['layers']):
            reference = walk[phase % len(walk)]['state']
            assert all(state[2][:2] == reference[:2] for state in layer)
            assert len(layer) <= 40*(2 if avoid else 1)
    graphs = {2: graph}
    for depth in range(3, maximum_depth+1):
        graphs[depth] = lift_graph(base, depth, graphs[depth-1], avoid)
    return graphs


def first_bad_naive_lift(base, graphs):
    """Find an accepted edge where omitting the lower quotient parity fails."""
    for depth in sorted(graphs):
        if depth < 3:
            continue
        graph, old = graphs[depth], graphs[depth-1]
        live = live_layers(graph)
        walk = root_cycle(base)
        for phase, edges in enumerate(graph['edges']):
            for source, symbol, output, target in edges:
                if target not in live[phase+1]:
                    continue
                state, following = graph['layers'][phase][source], graph['layers'][phase+1][target]
                lower_old, lower_new = old['layers'][phase][state[0]], old['layers'][phase+1][following[0]]
                h, k, parity = lift_coordinates(base, depth, walk[phase], lower_old, lower_new, state[2], state[3])
                if not parity:
                    continue
                scale = 2**(depth-2)
                naive_h, naive_k = h-scale, k-scale
                reference = walk[phase]['target_state']
                r = reference[4]+reference[1]-reference[0]
                error = (scale*(normalized(following[1])-r)-(base//2)*naive_h-naive_k) % (scale*(base+1))
                assert error != 0
                return {'base': base, 'depth': depth, 'phase': phase,
                        'source': state, 'target': following, 'lower_source': lower_old,
                        'lower_target': lower_new, 'input': symbol, 'output': output,
                        'correct_heights': [h, k], 'naive_heights': [naive_h, naive_k],
                        'naive_residue_error': error, 'quotient_parity': 1,
                        'edge_on_complete_accepted_prefix_path': True,
                        'finite_center_realizability_asserted': False}
    return None
