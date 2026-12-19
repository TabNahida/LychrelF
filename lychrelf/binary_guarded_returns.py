"""Guarded return graphs and component-specific finite path bounds.

All raw return edges are inherited from the frozen flexible-carry graph.
Only source/output guards and recurrent projection constrain the new lifts.
"""
from copy import deepcopy
import gzip
import json
from pathlib import Path

from .binary_overflow_schedule import component_certificate

ROOT = Path(__file__).resolve().parents[1]
FROZEN = 'results/binary_flexible_returns_certificate.json.gz'


def component_bounds(layers):
    """Keep a separate lifted path budget for each parent cyclic component."""
    child = None
    for layer in reversed(layers):
        components = layer['components']
        membership = {v: i for i, vertices in enumerate(components) for v in vertices}
        cyclic = {membership[v] for v in layer['retained_indices']}
        costs = [0] * len(components)
        parent_labels = []
        if child is not None:
            index = {tuple(state): i for i, state in enumerate(layer['states'])}
            modulus = 1 << layer['width']
            for child_component, distance in zip(child['components'], child['component_distances']):
                parents = {membership[index[(child['states'][v][0] % modulus,
                                              child['states'][v][1] // 2)]]
                           for v in child_component}
                assert len(parents) == 1
                parent = next(iter(parents))
                assert parent in cyclic
                parent_labels.append(parent)
                costs[parent] = max(costs[parent], distance)
        outgoing = [set() for _ in components]
        for source, target in layer['edges']:
            a, b = membership[source], membership[target]
            if a != b:
                outgoing[a].add(b)
        distances = costs.copy()
        for source in sorted(range(len(components)), key=lambda i: layer['component_ranks'][i]):
            for target in outgoing[source]:
                distances[target] = max(distances[target], distances[source] + 1 + costs[target])
        layer['child_component_parents'] = parent_labels
        layer['component_costs'] = costs
        layer['component_distances'] = distances
        layer['supported_path_bound'] = max(distances, default=0)
        child = layer
    return layers[0]['supported_path_bound']


def guarded_batch(frozen, candidate_cap=1000):
    """Take exact induced lifts of the frozen all-compatible-carry relation."""
    if type(candidate_cap) is not int or candidate_cap < 1:
        raise ValueError('positive candidate cap required')
    previous_states, previous_edges = [(0, 0)], {((0, 0), (0, 0))}
    layers = []
    for old in frozen['layers']:
        width, modulus = old['width'], 1 << (old['width'] - 1)
        choices = ((0, 0),) if width <= 3 else ((0, 0), (0, 1), (1, 0), (1, 1))
        states = sorted((low + a * modulus, 2 * high + z)
                        for low, high in previous_states for a, z in choices)
        if len(states) > candidate_cap:
            return {'gaps': frozen['gaps'], 'candidate_cap': candidate_cap,
                    'status': 'candidate_cap_incomplete', 'layers': layers,
                    'frontier': {'width': width, 'candidate_states': len(states)}}
        old_index = {tuple(state): i for i, state in enumerate(old['states'])}
        inherited = [old_index[state] for state in states]
        new_index = {old_vertex: i for i, old_vertex in enumerate(inherited)}
        edges = []
        for a, b in old['edges']:
            if a not in new_index or b not in new_index:
                continue
            source, target = tuple(old['states'][a]), tuple(old['states'][b])
            projection = ((source[0] % modulus, source[1] // 2),
                          (target[0] % modulus, target[1] // 2))
            if projection in previous_edges:
                edges.append((new_index[a], new_index[b]))
        edges.sort()
        components, ranks, retained, internal = component_certificate(len(states), edges)
        layers.append({'width': width, 'states': states, 'frozen_vertex_indices': inherited,
                       'edges': edges, 'components': components, 'component_ranks': ranks,
                       'maximum_component_rank': max(ranks, default=0), 'retained_indices': retained})
        previous_states = [states[v] for v in retained]
        previous_edges = {(states[a], states[b]) for a, b in internal}
        if not previous_states:
            bound = component_bounds(layers)
            initial = 1 if frozen['gaps'] == [0] else 2
            return {'gaps': frozen['gaps'], 'candidate_cap': candidate_cap,
                    'inherited_width_limit': frozen['maximum_width'],
                    'status': 'empty_recurrent_core', 'frontier': None, 'layers': layers,
                    'guarded_middle_width_threshold': 2 * width,
                    'guarded_return_bound': bound, 'initial_unrestricted_returns': initial,
                    'all_middle_return_bound': initial + bound}
    return {'gaps': frozen['gaps'], 'candidate_cap': candidate_cap,
            'status': 'inherited_width_cap_incomplete', 'layers': layers,
            'frontier': {'width': frozen['maximum_width'] + 1,
                         'candidate_states': 4 * len(previous_states)}}


def build_certificate():
    frozen = json.loads(gzip.decompress((ROOT / FROZEN).read_bytes()))
    batches = [guarded_batch(batch) for batch in frozen['batches']]
    assert [batch['all_middle_return_bound'] for batch in batches] == [9, 57]
    controls = []
    for batch in frozen['batches']:
        original = deepcopy(batch['layers'])
        controls.append({'gaps': batch['gaps'], 'unrestricted_component_bound': component_bounds(original),
                         'original_global_component_bound': batch['uniform_bound']['maximum_returns_after_disjointness']})
    assert [row['unrestricted_component_bound'] for row in controls] == [21, 68]
    return {'schema': 'binary-guarded-returns-v1', 'batches': batches,
            'frozen_unrestricted_reweighting_controls': controls,
            'guards_at_each_return_boundary': 3, 'all_compatible_carries_retained': True,
            'palindrome_avoidance_assumed': False, 'new_width_or_candidate_cap_increase': False,
            'gap_two_or_larger_obstruction_asserted': False,
            'arbitrary_gap_infinite_return_exclusion_asserted': False}
