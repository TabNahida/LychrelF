"""Carry-free local exclusions and exact two-critical prefix controls."""
from hashlib import sha256
from itertools import product
import json

from .auxiliary_stationary_rays import root_cycle
from .odd_auxiliary_growth import ROOTS, inverse_edges
from .odd_single_critical_depth import (
    add, constant, insert, pull_stack, scale,
)


CONTROL_BASES = (887, 1455, 1983, 2295, 2447, 2703, 2823, 3327,
                 3495, 4191, 4247, 4727, 4911, 5463, 5847, 5927,
                 6015, 7743, 10047)


def local_case(residue, depth, length):
    """Every carry is free; only the normalized pending values are reset."""
    if residue not in range(3, 64, 4) or (depth, length) not in ((2, 2), (3, 1)):
        raise ValueError('one of the 32 unbounded cases is required')
    m, base = (64, residue), (128, 2*residue+1)
    domain = ((25-residue+63)//64, None)
    references = [tuple(v//4 for v in add(scale(7, m), constant(3))),
                  tuple(v//2 for v in add(m, constant(-1))), m, constant(0),
                  add(scale(2, m), constant(-1)), constant(4),
                  add(scale(2, m), constant(-10)), constant(22)]
    heights = [0, int(length == 2), -1, 0, 0, 0, 0, 0]
    rows = [(a, d, e, f, add(references[0], constant(f-e)))
            for a, d, e, f in product((0, 1), repeat=4)]
    graph = {stack: [domain] for stack in product(rows, repeat=depth)}
    layers = [graph]
    for j in range(7):
        y = add(references[j], references[j+1], scale(heights[j]+heights[j+1], m))
        following = {}
        for stack, intervals in graph.items():
            for allowed in intervals:
                for target, final in pull_stack(base, stack, y, allowed):
                    insert(following, target, final)
        graph = following
        layers.append(graph)
    assert not graph
    return {'residue': residue, 'depth': depth, 'interval_length': length,
            'parameter_domain': domain, 'reference_normalized': references,
            'heights': heights,
            'state_domain_counts': [sum(map(len, layer.values())) for layer in layers],
            'layers': [[{'stack': stack, 'domains': domains}
                        for stack, domains in sorted(layer.items())] for layer in layers]}


def layer_digest(states):
    return sha256(json.dumps(sorted(states), separators=(',', ':')).encode()).hexdigest()


def integer_pull(base, states, output):
    following = set()
    for stack in states:
        paths = [((), output)]
        for state in stack:
            paths = [(prefix+(target,), x) for prefix, y in paths
                     for x, target in inverse_edges(base, state, y)]
        following.update(target for target, _ in paths)
    return following


def whole_control(base):
    walk, m = root_cycle(base), base//2
    sites = [j for j, row in enumerate(walk) if row['second_sum'] == base-1]
    assert len(sites) == 2 and (base+5) % 8 == 4
    stop = sites[1]-2
    states = set(product(ROOTS, repeat=3))
    prefix = [{'count': len(states), 'sha256': layer_digest(states)}]
    for row in walk[:stop]:
        states = integer_pull(base, states, row['input_symbol'])
        prefix.append({'count': len(states), 'sha256': layer_digest(states)})
    boundary = sorted(states)
    normalized = states
    if walk[sites[1]]['state'][0]:
        normalized = {tuple(tuple(1-v for v in q[:4])+(2*m-q[4],)
                            for q in stack) for stack in states}
    R = (7*m+3)//4
    expected = {((1, 1, 0, f0, R+f0), (1, 1, 0, f1, R+f1),
                 (a, d, e, f2, R-e+f2))
                for f0, f1, a, d, e, f2 in product((0, 1), repeat=6)}
    assert normalized == expected
    cases = []
    for length in (1, 2):
        height = [0]*(len(walk)+1)
        for j in range(sites[1]-length+1, sites[1]+1):
            height[j] = (2*walk[sites[1]]['state'][0]-1)*(-1)**(sites[1]-j)
        frontier, layers = states, []
        for j in range(stop, sites[1]+5):
            y = walk[j]['input_symbol']+m*(height[j]+height[j+1])
            frontier = integer_pull(base, frontier, y)
            layers.append({'count': len(frontier), 'sha256': layer_digest(frontier)})
        assert not frontier
        cases.append({'interval_lengths': [0, length], 'layers': layers})
    inverse_edges.cache_clear()
    return {'base': base, 'pair_count': len(walk), 'critical_phases': sites,
            'boundary_phase': stop, 'boundary_states': boundary,
            'prefix_layers': prefix, 'cases': cases}


def build():
    return {'schema': 'odd-two-critical-reset-v1',
            'base_scope': 'stationary-positive odd b>=51, q=2, v2(b+5)=2',
            'parameter_scope': 'm=64*t+r, r=3,7,...,63, integer t with m>=25',
            'uniform_second_site_length_two_exclusion': True,
            'uniform_three_row_normalized_reset_asserted': False,
            'uniform_fourth_entry_exclusion_asserted': False,
            'all_width_growth_bound_asserted': False,
            'ordinary_lychrel_existence_asserted': False,
            'remaining_selection': [0, 1],
            'conditional_last_row_reset': 'rho_2=R at phase i2-2 in the complemented A model',
            'symbolic_cases': [local_case(r, d, ell) for d, ell in ((2, 2), (3, 1))
                               for r in range(3, 64, 4)],
            'whole_root_controls': [whole_control(b) for b in CONTROL_BASES]}
