#!/usr/bin/env python3
"""Independent complete carry graphs and literal finite-center checks in base six."""
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_stationary_plateau_buffers import independent_edges, plateau, prefix, reachable
from scripts.validate_binary_flexible_returns import check_components
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/even_core_checkpoint_verification.json'
CHECKPOINT_SHA = 'f0aba0f28fafe3c203de7f72b7cd9360e683ca54aa65e53a78fcb56862ec18e5'
PATTERNS = [list(map(int, row.split(','))) for row in (
    '1,0,9,3,0,1,5,6,6,7,7,9,10,9,6,7,10,10,6,3,3,4,2,6',
    '3,4,2,3,2,3,8,6,3,6,8,7,8,8,5,6,9,10,6,3,3,4,2,6',
    '2,5,7,5,5,6,1,7,4,4,2,5,5,2,1,2,5,8,6,3,3,4,2,6')]
LOSSES = [2, 2, 3]
BOUND_FILES = {
    'docs/temporal-plateau-buffers.md', 'lychrelf/temporal_plateau_buffers.py',
    'scripts/certify_temporal_plateau_buffers.py', 'scripts/validate_temporal_plateau_buffers.py',
    'tests/test_temporal_plateau_buffers.py', CHECKPOINT,
    'lychrelf/stationary_plateau_buffers.py', 'lychrelf/binary_overflow_schedule.py',
    'scripts/validate_stationary_plateau_buffers.py', 'scripts/validate_binary_flexible_returns.py',
    'scripts/validate_binary_guarded_returns.py', 'docs/stationary-plateau-buffers.md',
    'docs/one-digit-plateaus.md',
}


def verify_contract(data):
    assert data['schema'] == 'temporal-plateau-buffers-v1'
    assert (data['base'], data['temporal_period'], data['radial_period']) == (6, 3, 24)
    assert data['patterns'] == PATTERNS and data['losses'] == LOSSES
    assert data['seven_pairs_per_three_maps'] is True
    assert data['arbitrary_finite_center_allowed'] is True
    assert data['unbounded_finite_plateau_proved'] is True
    assert data['one_fixed_finite_seed_infinite_survival_asserted'] is False
    assert data['ordinary_lychrel_existence_asserted'] is False
    assert data['higher_period_diagnostics_used_as_proof'] is False


def verify_period_two(graph):
    assert (graph['base'], graph['period'], graph['state_cap']) == (6, 2, 100000)
    assert graph['status'] == 'complete' and graph['complete'] is True
    states = [tuple(map(tuple, state)) for state in graph['states']]
    roots = list(product([(1, 0, 0, h, h) for h in (0, 1)], repeat=2))
    assert states[:4] == roots and graph['starts'] == list(range(4))
    assert len(set(states)) == len(states)
    index = {state: i for i, state in enumerate(states)}
    expected = set()
    for source, (first, second) in enumerate(states):
        for symbol in range(11):
            for middle, next_first in independent_edges(6, first, symbol):
                for final, next_second in independent_edges(6, second, middle):
                    if final == symbol:
                        target = next_first, next_second
                        assert target in index, 'missing composed carry state'
                        expected.add((source, index[target], (symbol, middle)))
    actual = [(a, z, tuple(labels)) for a, z, labels in graph['edges']]
    assert len(actual) == len(set(actual)) and set(actual) == expected
    assert reachable(len(states), graph['starts'], actual) == set(range(len(states)))
    check_components(states, [(a, z) for a, z, _ in actual],
                     {**graph, 'retained_indices': graph['cyclic_vertices'],
                      'maximum_component_rank': max(graph['component_ranks'], default=0)})
    assert not graph['cyclic_vertices']
    assert (len(states), len(actual)) == (13, 9)
    outgoing = {source for source, _, _ in actual}
    assert all(target not in outgoing for _, target, _ in actual)
    return {'states': len(states), 'edges': len(actual), 'cyclic_vertices': 0,
            'complete': True, 'every_edge_target_dead': True,
            'two_phase_radial_ray_excluded': True}


def verify_buffer(graph, phase):
    assert graph['base'] == 6 and graph['temporal_phase'] == phase
    assert graph['input_pattern'] == PATTERNS[phase]
    assert graph['output_pattern'] == PATTERNS[(phase+1) % 3]
    assert 0 <= graph['input_pattern'][0] <= 4
    states = [(j, tuple(state)) for j, state in graph['states']]
    assert graph['starts'] == [0, 1]
    assert states[:2] == [(0, (1, 0, 0, carry, carry)) for carry in (0, 1)]
    assert len(set(states)) == len(states)
    assert all(0 <= j < 24 for j, _ in states)
    index = {state: i for i, state in enumerate(states)}
    expected = set()
    for source, (j, state) in enumerate(states):
        for output, next_state in independent_edges(6, state, PATTERNS[phase][j]):
            key = (j+1) % 24, next_state
            assert key in index, 'missing reachable boundary'
            expected.add((source, index[key], output))
    actual = [tuple(edge) for edge in graph['edges']]
    assert len(actual) == len(set(actual)) and set(actual) == expected
    assert reachable(len(states), [0, 1], actual) == set(range(len(states)))
    wrong = [i for i, (source, _, output) in enumerate(actual)
             if output != PATTERNS[(phase+1) % 3][states[source][0]]]
    assert graph['incorrect_output_edges'] == wrong
    starts = {actual[i][1] for i in wrong}
    cone = reachable(len(states), starts, actual)
    ranks = graph['incorrect_continuation_ranks']
    assert [row[0] for row in ranks] == sorted(cone)
    assert all(type(rank) is int and rank >= 0 for _, rank in ranks)
    ranks = dict(ranks)
    outgoing = [[] for _ in states]
    for source, target, _ in actual:
        outgoing[source].append(target)
    for source in cone:
        assert all(target in cone and ranks[target] < ranks[source] for target in outgoing[source])
        assert ranks[source] == max([0]+[1+ranks[target] for target in outgoing[source]])
    maximum = max(ranks[source] for source in starts)
    assert graph['maximum_pairs_after_incorrect_output'] == maximum == LOSSES[phase]-1
    assert graph['prefix_pairs_lost_per_map'] == maximum+1
    assert (len(states), len(actual), len(wrong), len(cone)) == (96, 96, [50, 50, 53][phase], [50, 50, 53][phase])
    return {'temporal_phase': phase, 'states': len(states), 'edges': len(actual),
            'incorrect_output_edges': len(wrong), 'incorrect_continuation_vertices': len(cone),
            'maximum_pairs_after_incorrect_output': maximum, 'prefix_pairs_lost_per_map': maximum+1,
            'all_inward_carry_choices_checked': True}


def canonical_seed(phase, pairs, center_width=1, center=0):
    width = 2*pairs+center_width
    value = center*6**pairs
    for depth in range(pairs):
        pair_sum = PATTERNS[phase][depth % 24]
        low, high = min(pair_sum, 5), max(0, pair_sum-5)
        value += low*6**depth+high*6**(width-1-depth)
    return value, width


def verify_finite_controls(lifetimes):
    one_step = []
    for phase in range(3):
        controls = 0
        for pairs in range(1, 50):
            for center_width in range(3):
                for center in range(6**center_width):
                    value, width = canonical_seed(phase, pairs, center_width, center)
                    result = plateau(value, width, 6)
                    assert result is not None
                    retained = max(0, pairs-LOSSES[phase])
                    assert prefix(*result, 6, retained) == [PATTERNS[(phase+1) % 3][i % 24] for i in range(retained)]
                    controls += 1
        one_step.append(controls)
    split_controls = 0
    for phase in range(3):
        for pairs in range(1, 4):
            sums = PATTERNS[phase][:pairs]
            choices = [[(a, s-a) for a in range(6) if 0 <= s-a < 6] for s in sums]
            for split in product(*choices):
                for center_width in range(3):
                    width = 2*pairs+center_width
                    exterior = sum(a*6**i+h*6**(width-1-i) for i, (a, h) in enumerate(split))
                    for center in range(6**center_width):
                        result = plateau(exterior+center*6**pairs, width, 6)
                        assert result is not None
                        retained = max(0, pairs-LOSSES[phase])
                        assert prefix(*result, 6, retained) == PATTERNS[(phase+1) % 3][:retained]
                        split_controls += 1
    guaranteed = []
    for initial_phase in range(3):
        for pairs in (7, 14, 21, 49):
            value, width = canonical_seed(initial_phase, pairs)
            phase, remaining, steps = initial_phase, pairs, 0
            while remaining > 0:
                assert prefix(value, width, 6, remaining) == [PATTERNS[phase][i % 24] for i in range(remaining)]
                result = plateau(value, width, 6)
                assert result is not None
                value, width = result
                remaining -= LOSSES[phase]
                phase = (phase+1) % 3
                steps += 1
            assert steps == 3*(pairs//7)
            guaranteed.append({'phase': initial_phase, 'pairs': pairs, 'guaranteed_maps_replayed': steps})
    assert [(row['pairs'], row['successful_plateau_maps']) for row in lifetimes] == [(24, 116), (48, 209), (72, 296), (96, 401), (120, 500)]
    for row in lifetimes:
        assert row['phase'] == 0 and row['center_digits'] == [0] and row['canonical_split'] is True
        value, width = canonical_seed(0, row['pairs'])
        for _ in range(row['successful_plateau_maps']):
            result = plateau(value, width, 6)
            assert result is not None
            value, width = result
        assert plateau(value, width, 6) is None
    return {'canonical_all_centers_per_phase': one_step, 'canonical_all_centers_total': sum(one_step),
            'all_boundary_splits_short_prefixes': split_controls,
            'guaranteed_map_controls': guaranteed, 'finite_lifetimes': lifetimes,
            'finite_lifetimes_extrapolated': False}


def validate(data, controls=True, check_hashes=True):
    verify_contract(data)
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT/CHECKPOINT).read_text()))
    assert preserved == 1040
    assert set(data['source_hashes']) == BOUND_FILES
    if check_hashes:
        for path, expected in data['source_hashes'].items():
            assert sha256((ROOT/path).read_bytes()).hexdigest() == expected, path
    assert len(data['buffer_graphs']) == 3
    return {'status': 'passed', 'preserved_non_overview_bindings': preserved,
            'imports_new_producer_arithmetic': False,
            'period_two_exclusion': verify_period_two(data['two_phase_obstruction']),
            'buffer_graphs': [verify_buffer(graph, phase) for phase, graph in enumerate(data['buffer_graphs'])],
            'finite_controls': verify_finite_controls(data['finite_lifetime_controls']) if controls else None,
            'base': 6, 'temporal_period': 3, 'radial_period': 24, 'losses': LOSSES,
            'arbitrary_finite_center_allowed': True, 'unbounded_finite_plateau_proved': True,
            'one_fixed_finite_seed_infinite_survival_asserted': False,
            'ordinary_lychrel_existence_asserted': False,
            'higher_period_diagnostics_used_as_proof': False}


def main():
    path = 'results/temporal_plateau_buffers_certificate.json.gz'
    result = validate(json.loads(gzip.decompress((ROOT/path).read_bytes())))
    result['certificate'] = path
    result['certificate_sha256'] = sha256((ROOT/path).read_bytes()).hexdigest()
    result['checkpoint'] = CHECKPOINT
    result['checkpoint_sha256'] = CHECKPOINT_SHA
    (ROOT/'results/temporal_plateau_buffers_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({key: value for key, value in result.items() if key not in ('buffer_graphs', 'finite_controls')}))


if __name__ == '__main__':
    main()
