"""Independently reconstruct eventual-ray graphs and literal finite centers."""
from collections import deque
from hashlib import sha256
from itertools import product
import gzip
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_stationary_plateau_buffers import independent_edges, prefix, reachable
from scripts.validate_binary_flexible_returns import check_components
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/radial_checkpoint_verification.json'
CHECKPOINT_SHA = '1363f8e2cb4f50c86231f18a652fef903e4bab55baff5f2fb8620a7505d7903c'
CERTIFICATE = 'results/eventual_temporal_buffers_certificate.json.gz'
BOUND_FILES = {
    CHECKPOINT, 'docs/eventual-temporal-buffers.md', 'lychrelf/eventual_temporal_buffers.py',
    'scripts/certify_eventual_temporal_buffers.py', 'scripts/validate_eventual_temporal_buffers.py',
    'tests/test_eventual_temporal_buffers.py', 'lychrelf/temporal_plateau_buffers.py',
    'lychrelf/stationary_plateau_buffers.py', 'lychrelf/binary_overflow_schedule.py',
    'scripts/validate_stationary_plateau_buffers.py', 'scripts/validate_binary_flexible_returns.py',
    'scripts/validate_binary_guarded_returns.py', 'docs/stationary-plateau-buffers.md',
    'docs/temporal-plateau-buffers.md', 'docs/one-digit-plateaus.md',
    'results/stationary_plateau_buffers_certificate.json.gz',
    'lychrelf/radial_plateau.py',
}

SPECS = [{'base': 19,
  'offset': 17,
  'period': 3,
  'words': [[16, 27, 27, 19, 21, 27, 15, 13, 22, 21, 12, 11, 8, 12, 23, 13, 36, 20, 13, 27],
            [16, 33, 35, 20, 8, 23, 30, 22, 16, 12, 12, 11, 20, 23, 15, 18, 27, 20, 13, 27]],
  'losses': [1, 2]},
 {'base': 24,
  'offset': 3,
  'period': 8,
  'words': [[21, 34, 35, 38, 36, 30, 18, 26, 37, 21, 24], [21, 42, 22, 8, 10, 16, 28, 20, 9, 25, 22]],
  'losses': [1, 1]},
 {'base': 25,
  'offset': 13,
  'period': 7,
  'words': [[22, 28, 17, 13, 6, 14, 26, 41, 17, 27, 10, 17, 36, 42, 33, 24, 28, 22, 23, 36],
            [22, 28, 17, 13, 14, 17, 8, 12, 21, 16, 25, 32, 34, 35, 30, 18, 7, 28, 44, 46]],
  'losses': [2, 1]},
 {'base': 26,
  'offset': 3,
  'period': 11,
  'words': [[7, 21, 26, 20, 12, 16, 24, 31, 28, 10, 19, 19, 15, 26],
            [15, 33, 18, 16, 40, 31, 31, 35, 16, 26, 34, 26, 19, 6]],
  'losses': [1, 1]},
 {'base': 29,
  'offset': 7,
  'period': 6,
  'words': [[26, 41, 16, 14, 33, 34, 34, 32, 28, 32, 36, 48, 48],
            [26, 50, 29, 6, 10, 21, 24, 20, 8, 8, 24, 28, 24]],
  'losses': [2, 2]},
 {'base': 35,
  'offset': 3,
  'period': 36,
  'words': [[10,
             17,
             9,
             32,
             61,
             56,
             53,
             56,
             52,
             36,
             39,
             30,
             4,
             27,
             47,
             33,
             30,
             45,
             56,
             63,
             52,
             49,
             50,
             29,
             14,
             14,
             12,
             6,
             13,
             36,
             35,
             29,
             45,
             57,
             60,
             48,
             31,
             34,
             26],
            [21,
             55,
             52,
             49,
             50,
             29,
             14,
             14,
             12,
             6,
             13,
             36,
             35,
             29,
             45,
             57,
             60,
             48,
             31,
             34,
             26,
             32,
             61,
             56,
             53,
             56,
             52,
             36,
             39,
             30,
             4,
             27,
             47,
             33,
             30,
             45,
             56,
             63,
             52]],
  'losses': [2, 2]}]


def check_two_phase(graph):
    base = graph['base']
    assert graph['period'] == 2 and graph['state_cap'] == 100000
    assert graph['complete'] is True and graph['status'] == 'complete'
    states = [tuple(map(tuple, row)) for row in graph['states']]
    roots = list(product([(1, 0, 0, h, h) for h in (0, 1)], repeat=2))
    assert states[:4] == roots and graph['starts'] == list(range(4))
    index = {q: i for i, q in enumerate(states)}
    assert len(index) == len(states)
    expected = set()
    for source, (first, second) in enumerate(states):
        for symbol in range(2*base-1):
            for middle, next_first in independent_edges(base, first, symbol):
                for output, next_second in independent_edges(base, second, middle):
                    if output == symbol:
                        target = next_first, next_second
                        assert target in index, 'missing reachable two-phase state'
                        expected.add((source, index[target], (symbol, middle)))
    actual = [(a, z, tuple(labels)) for a, z, labels in graph['edges']]
    assert len(actual) == len(set(actual)) and set(actual) == expected
    assert reachable(len(states), range(4), actual) == set(range(len(states)))
    check_components(states, [(a, z) for a, z, _ in actual],
        {**graph, 'retained_indices': graph['cyclic_vertices'],
         'maximum_component_rank': max(graph['component_ranks'], default=0)})
    return {'base': base, 'states': len(states), 'edges': len(actual),
            'cyclic_vertices': len(graph['cyclic_vertices']), 'complete': True}


def check_buffer(graph, spec, phase):
    base, words, offset = spec['base'], spec['words'], spec['offset']
    assert graph['base'] == base and graph['temporal_phase'] == phase
    assert graph['preperiod'] == offset and graph['radial_period'] == spec['period']
    assert graph['input_word'] == words[phase] and graph['output_word'] == words[1-phase]
    assert graph['complete'] is True and words[phase][0] <= base-2
    assert len(words[0]) == len(words[1]) == offset+spec['period']
    states = [(position, tuple(state)) for position, state in graph['states']]
    assert states[:2] == [(0, (1, 0, 0, h, h)) for h in (0, 1)] and graph['starts'] == [0, 1]
    index = {q: i for i, q in enumerate(states)}
    assert len(index) == len(states)
    expected = set()
    for source, (position, state) in enumerate(states):
        assert 0 <= position < len(words[phase])
        next_position = position+1 if position+1 < len(words[phase]) else offset
        for output, target in independent_edges(base, state, words[phase][position]):
            key = next_position, target
            assert key in index, 'missing reachable eventual-phase state'
            expected.add((source, index[key], output))
    actual = [tuple(edge) for edge in graph['edges']]
    assert len(actual) == len(set(actual)) and set(actual) == expected
    assert reachable(len(states), [0, 1], actual) == set(range(len(states)))
    incorrect = [i for i, (a, _, output) in enumerate(actual)
                 if output != words[1-phase][states[a][0]]]
    assert incorrect == graph['incorrect_output_edges']
    starts = {actual[i][1] for i in incorrect}
    cone = reachable(len(states), starts, actual)
    saved = graph['incorrect_continuation_ranks']
    assert [q for q, rank in saved] == sorted(cone)
    assert all(type(rank) is int and rank >= 0 for q, rank in saved)
    ranks = dict(saved)
    outgoing = [[] for _ in states]
    for source, target, _ in actual:
        outgoing[source].append(target)
    for q in cone:
        assert all(z in cone and ranks[z] < ranks[q] for z in outgoing[q])
        assert ranks[q] == max([0]+[ranks[z]+1 for z in outgoing[q]])
    maximum = max(ranks[q] for q in starts)
    assert graph['maximum_pairs_after_incorrect_output'] == maximum
    assert graph['prefix_pairs_lost_per_map'] == maximum+1 == spec['losses'][phase]
    return {'base': base, 'phase': phase, 'states': len(states), 'edges': len(actual),
            'incorrect_edges': len(incorrect), 'maximum_pairs_after_incorrect_output': maximum,
            'prefix_pairs_lost_per_map': maximum+1}


def sums(spec, phase, count):
    head = spec['words'][phase][:spec['offset']]
    cycle = spec['words'][phase][spec['offset']:]
    return (head+cycle*((max(0, count-len(head))+len(cycle)-1)//len(cycle)))[:count]


def seed(spec, phase, count, center, split=0):
    base = spec['base']
    low, high = [], []
    for i, total in enumerate(sums(spec, phase, count)):
        digit = min(total, base-1)
        if split == 1 or (split == 2 and i % 2):
            digit = total-digit
        low.append(digit)
        high.append(total-digit)
    digits = low+list(center)+high[::-1]
    return sum(d*base**i for i, d in enumerate(digits)), len(digits)


def plateau(value, width, base):
    """Literal fixed-width integer arithmetic, independent of radial updates."""
    def reverse(number):
        result = 0
        for _ in range(width):
            number, digit = divmod(number, base)
            result = base*result+digit
        assert number == 0
        return result
    first = value+reverse(value)+1
    if first >= base**width:
        return None
    return first+reverse(first), width+1


def finite_controls(data):
    controls, replays, lifetimes = 0, 0, []
    for spec, saved in zip(SPECS, data['finite_lifetime_controls']):
        base, offset, period = spec['base'], spec['offset'], spec['period']
        counts = sorted({1, 2, offset-1, offset, offset+1, offset+period, offset+2*period})
        centers = [()]+[(d,) for d in range(base)]+[(0, 0), (0, base-1), (base-1, 0), (base-1, base-1)]
        for phase in (0, 1):
            for count in counts:
                for split in range(3):
                    for center in centers:
                        value, width = seed(spec, phase, count, center, split)
                        result = plateau(value, width, base)
                        assert result is not None
                        kept = max(0, count-spec['losses'][phase])
                        assert prefix(*result, base, kept) == sums(spec, 1-phase, kept)
                        controls += 1
            count = offset+3*period
            value, width = seed(spec, phase, count, ())
            current, remaining = phase, count
            while remaining > 0:
                assert prefix(value, width, base, remaining) == sums(spec, current, remaining)
                result = plateau(value, width, base)
                assert result is not None
                value, width = result
                remaining -= spec['losses'][current]
                current = 1-current
                replays += 1
        assert saved['base'] == base and saved['tail_repetitions'] == [1, 2, 4, 8]
        assert saved['phase'] == 0 and saved['center_digit'] == 0
        assert len(saved['lifetimes']) == 4
        for repetitions, lifetime in zip(saved['tail_repetitions'], saved['lifetimes']):
            value, width = seed(spec, 0, offset+period*repetitions, (0,))
            for _ in range(lifetime):
                result = plateau(value, width, base)
                assert result is not None
                value, width = result
            assert plateau(value, width, base) is None
        lifetimes.append(saved)
    return {'one_step_split_and_center_controls': controls,
            'guaranteed_maps_replayed': replays, 'finite_lifetimes': lifetimes,
            'lifetime_extrapolation_used': False}


def check_center_probe(probe, replay=True):
    assert {k: v for k, v in probe.items() if k != 'rows'} == {
        'base': 19, 'phase': 0, 'input_tail_copies': 2, 'output_tail_copies': 3,
        'maps': 6, 'all_tail_counts_asserted': False, 'termination_asserted': False}
    expected = [[list(source), [26, 12, 19]]
                for source in product((20, 29), (4, 13), (27, 36))]
    rows = probe['rows']
    assert len(rows) == 7
    assert [row['checked'] for row in rows] == [1, 19, 37, 703, 1369, 26011, 50653]
    for width, saved in enumerate(rows):
        assert saved['center_width'] == width
        assert saved['transitions'] == (expected if width == 6 else [])
        assert saved['transition_count'] == len(saved['transitions'])
        if not replay:
            continue
        transitions, checked = [], 0
        for pairs in product(range(37), repeat=width//2):
            for middle in (range(19) if width % 2 else (None,)):
                low = [min(total, 18) for total in pairs]
                high = [total-digit for total, digit in zip(pairs, low)]
                center = low+([] if middle is None else [middle])+high[::-1]
                value, current_width = seed(SPECS[0], 0, 23, center)
                for _ in range(6):
                    result = plateau(value, current_width, 19)
                    if result is None:
                        break
                    value, current_width = result
                else:
                    if prefix(value, current_width, 19, 26) == sums(SPECS[0], 0, 26):
                        digits = []
                        for _ in range(current_width):
                            value, digit = divmod(value, 19)
                            digits.append(digit)
                        inner = digits[26:-26]
                        residual = [inner[i]+inner[-i-1] for i in range(width//2)]
                        if width % 2:
                            residual.append(2*inner[width//2])
                        source = list(pairs)+([] if middle is None else [2*middle])
                        transitions.append([source, residual])
                checked += 1
        assert transitions == saved['transitions'] and checked == saved['checked']
    return {'radial_centers_checked': sum(row['checked'] for row in rows),
            'transitions': 8, 'center_preserving_transitions': 0,
            'independent_literal_replay_performed': replay,
            'input_tail_copies': 2, 'all_tail_counts_asserted': False}


def check_growth_restriction(row):
    assert row == {
        'architecture': 'same phase head, same finite radial center, q additional tail triples after 6q maps',
        'tail_sum': 60, 'source_must_be_even': True, 'q_divisible_by': 3,
        'map_period_divisible_by': 18, 'necessary_only': True}
    # The recurrence of residues is periodic modulo eighteen after one map.
    # Six maps give 9v+12 relative to v, and six more add twelve.
    for value in range(18):
        following = value
        for q in range(1, 7):
            for _ in range(6):
                following = (4*following+2) % 18
            assert (following-value) % 18 == (9*value+12*q) % 18
            assert ((following-value-60*q) % 18 == 0) == (value % 2 == 0 and q % 3 == 0)
    assert pow(4, 6, 18) == 10
    assert 2*sum(4**j for j in range(6)) % 18 == 12
    return {'modulus': 18, 'six_map_affine_multiplier': 10,
            'six_map_affine_constant': 12, 'tail_sum': 60,
            'necessary_map_period_divisible_by': 18, 'sufficiency_asserted': False}


def validate(data, controls=True, hashes=True):
    assert data['schema'] == 'eventual-temporal-buffers-v1' and data['temporal_period'] == 2
    assert data['specifications'] == SPECS
    bases = [19, 24, 25, 26, 29, 35]
    assert data['new_unbounded_finite_plateau_bases'] == bases
    assert data['odd_bases_with_unbounded_finite_plateaus'] == [19, 25, 29, 35]
    for key in ('arbitrary_finite_centers_and_digit_splits', 'temporal_period_one_excluded_in_new_bases'):
        assert data[key] is True
    for key in ('one_fixed_finite_seed_infinite_survival_asserted', 'ordinary_lychrel_existence_asserted',
                'all_odd_base_core_termination_asserted'):
        assert data[key] is False
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == 1068
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1068
    assert set(data['source_hashes']) == BOUND_FILES
    if hashes:
        for name, expected in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    assert [g['base'] for g in data['complete_two_phase_graphs']] == list(range(3, 37))
    graphs = [check_two_phase(g) for g in data['complete_two_phase_graphs']]
    positive = [g['base'] for g in graphs if g['cyclic_vertices']]
    assert positive == data['two_phase_ray_positive_bases'] == [4, 10, 12, 16, 18, 19, 22, 24, 25, 26, 28, 29, 34, 35]
    frozen = json.loads(gzip.decompress((ROOT/'results/stationary_plateau_buffers_certificate.json.gz').read_bytes()))
    stationary = {g['base']: g for g in frozen['fixed_graphs']}
    assert all(not stationary[base]['cyclic_vertices'] for base in bases)
    assert len(data['buffer_graphs']) == 12
    return {'status': 'eventual_temporal_buffers_independently_verified',
            'preserved_non_overview_bindings': 1068, 'imports_new_producer_arithmetic': False,
            'two_phase_graphs': graphs, 'two_phase_ray_positive_bases': positive,
            'new_unbounded_finite_plateau_bases': bases,
            'odd_bases_with_unbounded_finite_plateaus': [19, 25, 29, 35],
            'buffer_graphs': [check_buffer(data['buffer_graphs'][2*i+p], spec, p)
                              for i, spec in enumerate(SPECS) for p in (0, 1)],
            'base19_growth_return_restriction': check_growth_restriction(data['base19_growth_return_restriction']),
            'base19_center_probe': check_center_probe(data['base19_center_probe'], replay=controls),
            'finite_controls': finite_controls(data) if controls else None,
            'arbitrary_finite_centers_and_digit_splits': True,
            'temporal_period_one_excluded_in_new_bases': True,
            'one_fixed_finite_seed_infinite_survival_asserted': False,
            'ordinary_lychrel_existence_asserted': False,
            'all_odd_base_core_termination_asserted': False}


def main():
    result = validate(json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes())))
    result.update({'certificate': CERTIFICATE, 'certificate_sha256': sha256((ROOT/CERTIFICATE).read_bytes()).hexdigest(),
                   'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA})
    (ROOT/'results/eventual_temporal_buffers_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({key: value for key, value in result.items() if key not in ('two_phase_graphs', 'buffer_graphs', 'finite_controls')}))
    print(json.dumps({'two_phase_states': sum(g['states'] for g in result['two_phase_graphs']),
                      'two_phase_edges': sum(g['edges'] for g in result['two_phase_graphs']),
                      'buffer_states': sum(g['states'] for g in result['buffer_graphs']),
                      'buffer_edges': sum(g['edges'] for g in result['buffer_graphs']),
                      'finite_controls': result['finite_controls']['one_step_split_and_center_controls'],
                      'guaranteed_maps_replayed': result['finite_controls']['guaranteed_maps_replayed']}))


if __name__ == '__main__':
    main()
