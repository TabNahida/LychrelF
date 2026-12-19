#!/usr/bin/env python3
"""Rebuild guarded graph arithmetic and parent-specific condensation costs."""
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_flexible_returns import (
    check_components, check_small_initial_controls, independent_targets, reference_walk,
)

CHECKPOINT = 'results/guard_checkpoint_verification.json'
CHECKPOINT_SHA = 'cd8bdb5f31f13395dd0383ea4e4a3b375356f410870701a67b03ce12314beae2'


def digest(name):
    return hashlib.sha256((ROOT / name).read_bytes()).hexdigest()


def preserve(record):
    total = 0
    for key, item in record.items():
        if key == 'overview_documents_sha256':
            continue
        if key.endswith('sha256') and isinstance(item, dict):
            for path, expected in item.items():
                assert digest(path) == expected, path
                total += 1
        elif key.endswith('_sha256') and isinstance(item, str) and isinstance(record.get(key[:-7]), str):
            assert digest(record[key[:-7]]) == item, record[key[:-7]]
            total += 1
        elif isinstance(item, dict):
            total += preserve(item)
    return total


def verify_bounds(layers, check_records=True):
    """Incoming-edge DP, with child SCC budgets grouped by projected parent."""
    summaries, child = [], None
    for layer in reversed(layers):
        vertices = {tuple(state): i for i, state in enumerate(layer['states'])}
        memberships = {v: i for i, part in enumerate(layer['components']) for v in part}
        cyclic = {memberships[v] for v in layer['retained_indices']}
        costs = [0 for _ in layer['components']]
        parent_labels = []
        if child is not None:
            next_layer, next_distances = child
            for part, distance in zip(next_layer['components'], next_distances):
                projected = set()
                for vertex in part:
                    low, high = next_layer['states'][vertex]
                    state = (low & ((1 << layer['width']) - 1), high >> 1)
                    projected.add(memberships[vertices[state]])
                assert len(projected) == 1
                parent = projected.pop()
                assert parent in cyclic
                parent_labels.append(parent)
                costs[parent] = max(costs[parent], distance)
        incoming = [set() for _ in layer['components']]
        for a, b in layer['edges']:
            source, target = memberships[a], memberships[b]
            if source != target:
                incoming[target].add(source)
        distances = [None] * len(costs)
        for target in sorted(range(len(costs)), key=lambda i: layer['component_ranks'][i]):
            assert all(distances[source] is not None for source in incoming[target])
            distances[target] = costs[target] + max([0] + [distances[source] + 1 for source in incoming[target]])
        bound = max(distances, default=0)
        if check_records:
            assert layer['child_component_parents'] == parent_labels
            assert layer['component_costs'] == costs
            assert layer['component_distances'] == distances
            assert layer['supported_path_bound'] == bound
        summaries.append([layer['width'], bound])
        child = layer, distances
    return summaries[-1][1], list(reversed(summaries))


def verify_batch(batch, frozen, check_arithmetic=True):
    assert batch['gaps'] == frozen['gaps'] in ([0], [0, 1])
    assert batch['status'] == 'empty_recurrent_core' and batch['frontier'] is None
    assert batch['candidate_cap'] == 1000
    assert batch['inherited_width_limit'] == frozen['maximum_width']
    expected_width = 9 if batch['gaps'] == [0] else 21
    assert len(batch['layers']) == expected_width
    previous_states, previous_edges = [(0, 0)], {((0, 0), (0, 0))}
    walks = [reference_walk(gap) for gap in batch['gaps']]
    counts = []
    for width, (layer, old) in enumerate(zip(batch['layers'], frozen['layers']), 1):
        assert layer['width'] == old['width'] == width
        modulus = 1 << (width - 1)
        choices = ((0, 0),) if width <= 3 else ((0, 0), (0, 1), (1, 0), (1, 1))
        states = [tuple(state) for state in layer['states']]
        assert states == sorted((u + modulus*a, 2*v + z) for u, v in previous_states for a, z in choices)
        assert len(states) <= 1000
        index = {state: i for i, state in enumerate(states)}
        old_index = {tuple(state): i for i, state in enumerate(old['states'])}
        assert layer['frozen_vertex_indices'] == [old_index[state] for state in states]
        def admissible(source, target):
            return target in index and ((source[0] % modulus, source[1] // 2),
                                        (target[0] % modulus, target[1] // 2)) in previous_edges
        inherited = set()
        for a, b in old['edges']:
            source, target = tuple(old['states'][a]), tuple(old['states'][b])
            if source in index and admissible(source, target):
                inherited.add((index[source], index[target]))
        edges = [tuple(edge) for edge in layer['edges']]
        assert edges == sorted(inherited)
        if check_arithmetic:
            actual = set()
            for i, source in enumerate(states):
                for walk in walks:
                    targets, _ = independent_targets(width, source, walk)
                    actual.update((i, index[target]) for target in targets if admissible(source, target))
            assert inherited == actual
        _, internal, _ = check_components(states, edges, layer)
        previous_states = [states[v] for v in layer['retained_indices']]
        previous_edges = {(states[a], states[b]) for a, b in internal}
        counts.append([width, len(states), len(edges), len(previous_states)])
    assert not previous_states
    bound, by_width = verify_bounds(batch['layers'])
    assert bound == batch['guarded_return_bound'] == (8 if batch['gaps'] == [0] else 55)
    assert batch['guarded_middle_width_threshold'] == 2 * expected_width
    initial = 1 if batch['gaps'] == [0] else 2
    assert batch['initial_unrestricted_returns'] == initial
    assert batch['all_middle_return_bound'] == initial + bound
    return {'gaps': batch['gaps'], 'graph_counts': counts, 'component_bounds_by_width': by_width,
            'guarded_return_bound': bound, 'all_middle_return_bound': initial + bound,
            'full_exterior_arithmetic_recomputed': check_arithmetic}


def validate(certificate, check_hashes=True, check_arithmetic=True):
    assert certificate['schema'] == 'binary-guarded-returns-v1'
    assert certificate['guards_at_each_return_boundary'] == 3
    assert certificate['all_compatible_carries_retained'] is True
    for key in ('palindrome_avoidance_assumed', 'new_width_or_candidate_cap_increase',
                'gap_two_or_larger_obstruction_asserted', 'arbitrary_gap_infinite_return_exclusion_asserted'):
        assert certificate[key] is False
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT / CHECKPOINT).read_text()))
    assert preserved == 864
    if check_hashes:
        for path, expected in certificate['source_hashes'].items():
            assert digest(path) == expected, path
    frozen = json.loads(gzip.decompress((ROOT / 'results/binary_flexible_returns_certificate.json.gz').read_bytes()))
    assert len(certificate['batches']) == len(frozen['batches']) == 2
    results = [verify_batch(batch, old, check_arithmetic) for batch, old in zip(certificate['batches'], frozen['batches'])]
    controls = []
    for old in frozen['batches']:
        bound, _ = verify_bounds(old['layers'], check_records=False)
        controls.append({'gaps': old['gaps'], 'unrestricted_component_bound': bound,
                         'original_global_component_bound': old['uniform_bound']['maximum_returns_after_disjointness']})
    assert certificate['frozen_unrestricted_reweighting_controls'] == controls
    assert [row['unrestricted_component_bound'] for row in controls] == [21, 68]
    short = check_small_initial_controls(frozen['small_initial_controls'])
    return {'status': 'passed', 'preserved_non_overview_bindings': preserved,
            'batches': results, 'unrestricted_reweighting_controls': controls,
            'initial_width_controls': short, 'imports_new_producer_arithmetic': False}


def main():
    path = ROOT / 'results/binary_guarded_returns_certificate.json.gz'
    result = validate(json.loads(gzip.decompress(path.read_bytes())))
    result['certificate_sha256'] = hashlib.sha256(path.read_bytes()).hexdigest()
    (ROOT / 'results/binary_guarded_returns_validation.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
