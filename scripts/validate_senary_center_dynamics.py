#!/usr/bin/env python3
"""Independent block algebra, complete carry relations, and bounded literal replay."""
import argparse
from functools import lru_cache
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import random
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/radial_checkpoint_verification.json'
CHECKPOINT_SHA = '1363f8e2cb4f50c86231f18a652fef903e4bab55baff5f2fb8620a7505d7903c'
PATTERNS = [list(map(int, row.split(','))) for row in (
    '1,0,9,3,0,1,5,6,6,7,7,9,10,9,6,7,10,10,6,3,3,4,2,6',
    '3,4,2,3,2,3,8,6,3,6,8,7,8,8,5,6,9,10,6,3,3,4,2,6',
    '2,5,7,5,5,6,1,7,4,4,2,5,5,2,1,2,5,8,6,3,3,4,2,6')]
BOUND_FILES = {
    'docs/senary-center-dynamics.md', 'lychrelf/senary_center_dynamics.py',
    'scripts/certify_senary_center_dynamics.py', 'scripts/validate_senary_center_dynamics.py',
    'scripts/senary_center_growth_search.cpp', 'tests/test_senary_center_dynamics.py',
    CHECKPOINT, 'lychrelf/temporal_plateau_buffers.py', 'lychrelf/stationary_plateau_buffers.py',
    'lychrelf/binary_overflow_schedule.py', 'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py', 'docs/temporal-plateau-buffers.md',
    'docs/one-digit-plateaus.md',
}


def digits(value, width):
    result = []
    for _ in range(width):
        value, digit = divmod(value, 6)
        result.append(digit)
    assert value == 0
    return result


def reversal(value, width):
    result = 0
    for digit in digits(value, width):
        result = 6*result+digit
    return result


def literal_step(value, width):
    h = value+reversal(value, width)+1
    if h >= 6**width:
        return None
    return h+reversal(h, width), width+1


def prefix(value, width, pairs):
    word = digits(value, width)
    return [word[i]+word[-1-i] for i in range(pairs)]


def construct(pattern, center, width, rng=None):
    # Build a most-significant-first digit list, independently of the producer's polynomial sum.
    low, high = [], []
    for symbol in pattern:
        a = min(symbol, 5) if rng is None else rng.randint(max(0, symbol-5), min(symbol, 5))
        low.append(a)
        high.append(symbol-a)
    word = high+list(reversed(digits(center, width)))+list(reversed(low))
    value = 0
    for digit in word:
        value = 6*value+digit
    return value, len(word)


def verify_contract(data):
    assert data['schema'] == 'senary-center-dynamics-v1'
    assert (data['base'], data['radial_period'], data['temporal_period']) == (6, 24, 3)
    assert data['patterns'] == PATTERNS
    for key in ('all_finite_center_widths_including_zero', 'all_legal_exterior_digit_splits',
                'two_branch_identity_proved', 'growth_cycle_sufficient_for_infinite_compressed_plateau'):
        assert data[key] is True
    for key in ('growth_cycle_found', 'canonical_family_termination_proved',
                'one_fixed_finite_seed_infinite_survival_asserted', 'ordinary_lychrel_existence_asserted',
                'failed_abstractions_used_as_proof'):
        assert data[key] is False
    assert data['boundary_path_cap'] == 20000
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == 1068


def verify_constants(rows):
    assert len(rows) == 3
    summaries = []
    for phase, row in enumerate(rows):
        assert row['phase'] == phase and row['width'] == 24
        pattern = PATTERNS[phase]
        a = sum(s*6**i for i, s in enumerate(pattern))
        b = sum(s*6**(23-i) for i, s in enumerate(pattern))
        alpha = a+1-6**24
        assert 0 <= alpha < 6**24 and 0 <= b < 6**24 and b % 6 == 0
        d = alpha+reversal(b, 24)
        q, remainder = divmod(b+reversal(alpha, 24), 6)
        assert remainder == 0 and 0 <= d+6**23 < 6**24 and 0 <= q < 6**24
        for key, value in (('A', a), ('B', b), ('alpha', alpha), ('D', d), ('Q', q)):
            assert row[key] == value
            if key != 'A':
                assert row[key+'_digits'] == ''.join(map(str, reversed(digits(value, 24))))
        assert row['radial_polynomial_mod35'] == a % 35 == 0
        for overflow in (0, 1):
            low = d+overflow*6**23
            assert low == alpha+reversal(b+overflow, 24)
            assert b+overflow+reversal(alpha, 24) == 6*q+overflow
            lo, hi = digits(low, 24), digits(q, 24)
            assert [lo[i]+hi[23-i] for i in range(24)] == PATTERNS[(phase+1) % 3][:-1]+[6+overflow]
        summaries.append({'phase': phase, 'both_overflow_branches_verified': True,
                          'radial_polynomial_mod35': 0})
    return summaries


@lru_cache(None)
def independent_edges(state, symbol):
    c, d, e, f, pending = state
    result = set()
    for next_c, next_d, next_e, next_f in product((0, 1), repeat=4):
        low = symbol+c-6*next_c
        high = symbol+next_d-6*d
        out_low = low+high+e-6*next_e
        out_high = low+high+next_f-6*f
        if all(0 <= digit < 6 for digit in (low, high, out_low, out_high)):
            result.add((out_low+pending, (next_c, next_d, next_e, next_f, out_high)))
    return result


def independent_paths(word):
    paths = {((1, 0, 0, high, high), ()) for high in (0, 1)}
    counts = [2]
    for symbol in word:
        paths = {(target, output+(emitted,)) for state, output in paths
                 for emitted, target in independent_edges(state, symbol)}
        assert len(paths) <= 20000
        counts.append(len(paths))
    return paths, counts


def verify_profiles(rows):
    assert len(rows) == 3
    for phase, row in enumerate(rows):
        assert row['phase'] == phase
        paths, counts = independent_paths(PATTERNS[phase])
        actual = {(tuple(profile['state']), tuple(profile['output'])) for profile in row['profiles']}
        assert len(row['profiles']) == len(actual) == 4 and actual == paths
        assert row['depth_counts'] == counts
        expected = {(tuple((1, overflow, 0, high, overflow+high)),
                     tuple(PATTERNS[(phase+1) % 3][:-1]+[6+overflow]))
                    for overflow, high in product((0, 1), repeat=2)}
        assert actual == expected
    return {'phases': 3, 'residual_profiles_per_phase': 4, 'all_paths_rebuilt': True}


def verify_terminal_graph(graph, start):
    assert graph['start'] == list(start)
    assert graph['status'] == 'complete_acyclic' and graph['complete'] is True
    assert graph['state_cap'] == 1000
    states = [tuple(word) for word in graph['states']]
    assert states[0] == start and len(set(states)) == len(states)
    assert all(len(word) == 4 and all(type(s) is int and 0 <= s <= 10 for s in word) for word in states)
    index = {state: i for i, state in enumerate(states)}
    expected = set()
    for source, word in enumerate(states):
        for _, output in independent_paths(word)[0]:
            assert output in index, 'missing reachable four-pair output'
            expected.add((source, index[output]))
    edges = [tuple(edge) for edge in graph['edges']]
    assert len(edges) == len(set(edges)) and set(edges) == expected
    reachable, queue = {0}, [0]
    for source in queue:
        for a, target in edges:
            if a == source and target not in reachable:
                reachable.add(target)
                queue.append(target)
    assert reachable == set(range(len(states)))
    ranks = graph['ranks']
    assert len(ranks) == len(states) and all(type(rank) is int and rank >= 0 for rank in ranks)
    for source in range(len(states)):
        targets = [z for a, z in edges if a == source]
        assert ranks[source] == max([0]+[1+ranks[target] for target in targets])
    assert graph['maximum_successful_maps'] == ranks[0] == max(ranks) == 3
    assert (len(states), len(edges)) == ((15, 16) if start[-1] == 4 else (23, 26))
    return {'start': start, 'states': len(states), 'edges': len(edges), 'maximum_successful_maps': 3}


def verify_context_witness(row):
    assert row['input_phase'] == 0 and row['input_protected_pairs'] == 61
    assert row['input_defect_window'] == [7, 2, 4, 8]
    word = [PATTERNS[0][i % 24] for i in range(61)]+[7, 2, 4, 8]
    assert row['input_word'] == word
    assert row['canonical_center_width'] == row['canonical_center_value'] == 0
    result = literal_step(*construct(word, 0, 0))
    assert result is not None
    output = prefix(*result, 65)
    assert row['actual_output_word'] == output
    first = next(i for i, symbol in enumerate(output) if symbol != PATTERNS[1][i % 24])
    assert row['output_first_mismatch'] == first == 62
    assert row['known_output_pairs'] == 65 and row['remaining_known_pairs'] == 65-first == 3
    assert row['fixed_four_pair_context_closed'] is False
    assert tuple(output) in {tail for _, tail in independent_paths(word)[0]}
    return {'actual_inward_mismatch_shift': 1, 'remaining_known_pairs': 3,
            'four_pair_context_incomplete': True}


def verify_modular_filter(row):
    expected = {'modulus': 35, 'odd_width_step_affine': [4, 2],
                'even_width_step_affine': [14, 7], 'odd_width_even_steps_affine': [21, 0],
                'even_width_even_steps_affine': [21, 30], 'odd_center_growth_edge_affine': [21, 0],
                'odd_center_growth_cycle_required_divisor': 7,
                'even_center_radial_mod7_filter_asserted': False}
    assert row == expected
    for residue in range(35):
        assert (14*(4*residue+2)+7) % 35 == 21*residue % 35
        assert (4*(14*residue+7)+2) % 35 == (21*residue+30) % 35
        for constant in (0, 30):
            assert (21*(21*residue+constant)+constant) % 35 == (21*residue+constant) % 35
        assert ((21*residue-residue) % 35 == 0) == (residue % 7 == 0)
    assert pow(6, 24, 35) == 1
    for pattern in PATTERNS:
        assert sum(s*pow(6, i, 35) for i, s in enumerate(pattern)) % 35 == 0
    return {'modulus': 35, 'affine_residues_checked': 35,
            'odd_center_cycle_required_divisor': 7, 'even_center_radial_mod7_filter_asserted': False}


def verify_padding_controls(record):
    assert record['exhaustive_maximum_center_width'] == 6
    assert record['exhaustive_total'] == 167961 and len(record['exhaustive']) == 7
    def check(phase, center, width, rng=None):
        value, total_width = construct(PATTERNS[phase], center, width, rng)
        result = literal_step(value, total_width)
        assert result is not None
        output, output_width = result
        overflow, h = divmod(center+reversal(center, width)+1, 6**width)
        assert prefix(output, output_width, 24) == PATTERNS[(phase+1) % 3][:-1]+[6+overflow]
        assert output//6**24 % 6**(width+1) == h+reversal(h, width)+overflow*6**width
        return overflow
    for width, row in enumerate(record['exhaustive']):
        counts = [0, 0]
        for center in range(6**width):
            for phase in range(3):
                counts[check(phase, center, width)] += 1
        assert row == {'center_width': width, 'all_centers_all_phases': 3*6**width,
                       'no_overflow': counts[0], 'overflow': counts[1]}
    random_record = record['random_arbitrary_split_controls']
    assert random_record['seed'] == 20261019 and random_record['count'] == 3000
    assert random_record['maximum_center_width'] == 128
    rng, counts = random.Random(20261019), [0, 0]
    for _ in range(3000):
        width = rng.randrange(129)
        center, phase = rng.randrange(6**width), rng.randrange(3)
        counts[check(phase, center, width, rng)] += 1
    assert random_record['no_overflow'] == counts[0] == 1511
    assert random_record['overflow'] == counts[1] == 1489
    return {'exhaustive_cases': 167961, 'random_cases': 3000, 'all_replayed_independently': True}


def verify_handoffs(rows):
    assert len(rows) == 3
    for phase, row in enumerate(rows):
        value, width = construct(PATTERNS[phase], 0, 1)
        first = None
        step = 0
        while (result := literal_step(value, width)) is not None:
            if first is None and prefix(value, width, 1)[0] != PATTERNS[(phase+step) % 3][0]:
                first = {'initial_phase': phase, 'arrival_time': step, 'width': width,
                         'current_phase': (phase+step) % 3, 'prefix': prefix(value, width, 4)}
            value, width = result
            step += 1
            assert step < 500
        assert first is not None
        first.update({'successful_maps_before_exit': step,
                      'successful_maps_after_arrival': step-first['arrival_time']})
        assert row == first
        assert row['arrival_time'] == [113, 121, 78][phase]
        assert row['successful_maps_after_arrival'] == 3
    # Check the explicit reinjection example and its first three maps for several block counts.
    assert literal_step(0, 1) == (2, 2) and literal_step(2, 2) == (35, 3)
    assert literal_step(35, 3) is None
    assert divmod(35+reversal(35, 3)+1, 6**3) == (1, 30)
    assert 30+reversal(30, 3)+6**3 == 276 and prefix(276, 4, 2) == [1, 5]
    for blocks in range(1, 4):
        value, width = construct(PATTERNS[0]*blocks, 0, 1)
        for _ in range(3):
            value, width = literal_step(value, width)
        assert prefix(value, width, 24*blocks) == PATTERNS[0]*(blocks-1)+PATTERNS[0][:-1]+[7]
        assert value//6**(24*blocks) % 6**4 == 276
    return {'all_three_handoffs_replayed': True, 'first_overflow_examples_replayed': 3}


def verify_growth_search(record, replay_max_width=8):
    assert type(replay_max_width) is int and 0 <= replay_max_width <= 8
    assert record['status'] == 'complete_in_declared_scope'
    assert record['maximum_center_width'] == 8
    assert (record['maps'], record['initial_blocks'], record['target_blocks']) == (48, 1, 2)
    assert record['larger_center_widths_excluded'] is False
    assert record['other_return_durations_excluded'] is False
    assert len(record['rows']) == 27
    replayed, declared = 0, 0
    for row, (width, phase) in zip(record['rows'], product(range(9), range(3))):
        count = 11**(width//2)*6**(width % 2)
        assert row['center_width'] == width and row['phase'] == phase and row['centers'] == count
        assert row['survive48'] == count and row['growth_edges'] == row['cycles'] == 0 and row['edges'] == []
        declared += count
        if width > replay_max_width:
            continue
        survivors, actual_edges = 0, []
        for code in range(count):
            remainder, center_sums = code, []
            for _ in range(width//2):
                remainder, symbol = divmod(remainder, 11)
                center_sums.append(symbol)
            center, center_width = construct(center_sums, remainder if width % 2 else 0, width % 2)
            assert center_width == width
            value, total_width = construct(PATTERNS[phase], center, width)
            for _ in range(48):
                result = literal_step(value, total_width)
                if result is None:
                    break
                value, total_width = result
            else:
                survivors += 1
                if prefix(value, total_width, 48) == PATTERNS[phase]*2:
                    middle = value//6**48 % 6**width
                    middle_digits = digits(middle, width)
                    target, place = 0, 1
                    for i in range(width//2):
                        target += place*(middle_digits[i]+middle_digits[-1-i])
                        place *= 11
                    if width % 2:
                        target += place*middle_digits[width//2]
                    actual_edges.append([code, target])
        assert survivors == row['survive48'] and actual_edges == row['edges']
        replayed += count
    assert declared == 74667
    return {'declared_maximum_center_width': 8, 'replayed_maximum_center_width': replay_max_width,
            'declared_inputs': declared, 'replayed_inputs': replayed,
            'unreplayed_larger_control_inputs': declared-replayed,
            'all_declared_results_replayed': replay_max_width == 8,
            'replayed_growth_edges': 0, 'larger_widths_or_other_durations_excluded': False,
            'independent_arithmetic': 'literal_integers'}


def validate(data, controls=True, check_hashes=True, growth_replay_width=8):
    verify_contract(data)
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT/CHECKPOINT).read_text()))
    assert preserved == 1068
    assert set(data['source_hashes']) == BOUND_FILES
    if check_hashes:
        for path, expected in data['source_hashes'].items():
            assert sha256((ROOT/path).read_bytes()).hexdigest() == expected, path
    assert len(data['terminal_prefix_graphs']) == 2
    result = {'status': 'structural_checks_passed', 'schema': data['schema'],
              'preserved_non_overview_bindings': preserved, 'imports_new_producer_arithmetic': False,
              'block_constants': verify_constants(data['block_constants']),
              'boundary_profiles': verify_profiles(data['boundary_profiles']),
              'terminal_prefix_graphs': [verify_terminal_graph(graph, start) for graph, start in
                  zip(data['terminal_prefix_graphs'], ((3, 6, 5, 4), (3, 6, 5, 2)))],
              'context_failure_witness': verify_context_witness(data['context_failure_witness']),
              'modular_filter': verify_modular_filter(data['modular_filter']),
              'controls_replayed': controls, 'padding_controls': None, 'handoff_controls': None,
              'growth_search': None, 'two_branch_identity_proved': True,
              'growth_cycle_sufficient_for_infinite_compressed_plateau': True,
              'growth_cycle_found': False, 'canonical_family_termination_proved': False,
              'failed_abstractions_used_as_proof': False,
              'ordinary_lychrel_existence_asserted': False,
              'one_fixed_finite_seed_infinite_survival_asserted': False}
    if controls:
        result['padding_controls'] = verify_padding_controls(data['padding_controls'])
        result['handoff_controls'] = verify_handoffs(data['handoff_controls'])
        result['growth_search'] = verify_growth_search(data['growth_search'], growth_replay_width)
        result['status'] = ('senary_center_dynamics_independently_verified' if growth_replay_width == 8
                            else 'senary_center_dynamics_partial_control_replay')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--growth-replay-width', type=int, default=8, choices=range(9),
                        help='default8 replays every growth input; smaller values report partial replay')
    args = parser.parse_args()
    path = 'results/senary_center_dynamics_certificate.json.gz'
    data = json.loads(gzip.decompress((ROOT/path).read_bytes()))
    result = validate(data, growth_replay_width=args.growth_replay_width)
    result.update({'certificate': path, 'certificate_sha256': sha256((ROOT/path).read_bytes()).hexdigest(),
                   'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA})
    if args.growth_replay_width == 8:
        (ROOT/'results/senary_center_dynamics_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
