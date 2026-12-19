#!/usr/bin/env python3
"""Independent symbolic-carry and finite-language audit of even absorption."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_odd_core_descent import (
    equivalence, inverse_add, inverse_prepend_zero, raw_core, normalize,
    feed, encoded_complement,
)
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/descent_checkpoint_verification.json'
CHECKPOINT_SHA = '79a395d1cfb589e86dc12e09fe86cec6797fe95d7a2115785c31f82ac5c0c069'
BOUND_FILES = {
    'docs/even-core-absorption.md', 'lychrelf/even_core_absorption.py',
    'scripts/certify_even_core_absorption.py', 'scripts/validate_even_core_absorption.py',
    'tests/test_even_core_absorption.py', CHECKPOINT,
    'docs/core-endpoint-dynamics.md', 'docs/odd-core-descent.md',
    'lychrelf/odd_core_descent.py', 'lychrelf/plateau_backward_languages.py',
    'scripts/validate_odd_core_descent.py', 'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_plateau_boundary_termination.py', 'scripts/validate_plateau_backward_languages.py',
}
TRUE_CLAIMS = (
    'exact_two_guards_then_normalized_last_one_impossible_all_even_bases',
    'normalized_overflowing_image_closed_under_guard_stripping',
    'quaternary_normalized_image_one_two_absorption_excluded',
    'quaternary_normalized_core_cycles_excluded',
)
FALSE_CLAIMS = ('quaternary_all_width_termination_asserted',
                'quaternary_infinite_core_orbit_asserted', 'ordinary_lychrel_existence_asserted')


def verify_contract(data):
    assert data['schema'] == 'even-core-absorption-v1' and data['state_cap'] == 20000
    assert data.get('exact_two_guard_obstruction_source_last_digit') == 'b/2'
    for key in TRUE_CLAIMS:
        assert data[key] is True
    for key in FALSE_CLAIMS:
        assert data[key] is False


def nonnegative_on_positive_integers(affine):
    slope, offset = affine
    return slope >= 0 and slope+offset >= 0


def verify_carry_table(data):
    """Check affine ranges for every integer q>=1, not a base census."""
    expected, rejected = [], []
    for low_in in (0, 1):
        for high_out in (0, 1):
            for low_out in (0, 1):
                # Parity of 2*S=b*(1+low_out+high_out)-1-low_in-high_in.
                high_in = 1-low_in
                slope = 1+low_out+high_out
                pair_sum = (slope, -1)
                low = (slope-2*low_out, low_in-1)
                high = (slope-2*high_out, high_in-1)
                bounds = (pair_sum, (4-slope, -1), low, high,
                          (2-low[0], -1-low[1]), (2-high[0], -1-high[1]))
                valid = all(nonnegative_on_positive_integers(bound) for bound in bounds)
                if valid:
                    expected.append({'source': [low_in, high_out], 'target': [low_out, high_in],
                                     'pair_sum_in_q': list(pair_sum)})
                    assert low[0]+high[0] == 2 and low[1]+high[1] == -1
                else:
                    # Both excluded branches fail a digit bound at every q>=1.
                    assert any(nonnegative_on_positive_integers((-a, -c-1)) for a, c in bounds)
                    rejected.append([low_in, high_out, low_out])
    assert data['even_guard_carry_transitions'] == expected and len(expected) == 6
    assert rejected == [[0, 0, 1], [1, 1, 0]]
    assert data['first_guard_inner_carries'] == [0, 0]
    next_states = [row['target'] for row in expected if row['source'] == [0, 0]]
    assert next_states == [[0, 1]] and data['second_guard_inner_carries'] == [0, 1]
    # At carry state (0,1), a residual last digit one requires both t digits b-1.
    # low_out=0 forces high_in=b>1; low_out=1 forces S=2b-1>2b-2.
    assert nonnegative_on_positive_integers((2, -2))
    # A one-digit residual requires 2*x=2b-1, impossible modulo two.
    assert (2*2-1) % 2 == 1
    return {'even_bases': 'all b=2q with integer q>=1', 'complete_guard_edges': len(expected),
            'rejected_bit_choices': rejected, 'affine_ranges_checked_symbolically': True,
            'exact_two_guard_last_one_pair_and_center_obstructions': True}


def verify_core_stage(target, stage, base, last):
    assert stage['original_last_digit'] == last
    summaries = []
    lower = stage['lower_inverse']
    nfa = inverse_add(target, base, 'L', 0)
    assert len(nfa[0]) == lower['counts'][0]
    result = equivalence(*nfa, lower['automaton'], base*base+base+1)
    assert lower['counts'][1:] == [result['nonempty_nfa_subsets'], len(lower['automaton']['rows'])]
    summaries.append(result)
    upper = stage['upper_inverse']
    assert upper['first_symbol'] == base-1-last
    nfa = inverse_add(lower['automaton'], base, 'Z', 1, base-1-last)
    assert len(nfa[0]) == upper['counts'][0]
    result = equivalence(*nfa, upper['automaton'], base*base+base+1)
    assert upper['counts'][1:] == [result['nonempty_nfa_subsets'], len(upper['automaton']['rows'])]
    summaries.append(result)
    head = stage['prepend_zero_inverse']
    nfa = inverse_prepend_zero(upper['automaton'], base)
    assert len(nfa[0]) == head['unminimized_states']
    summaries.append(equivalence(*nfa, head['automaton'], base*base+base+1))
    checked = 0
    for width in range(4):
        for value in range(base**width):
            result = raw_core(value, width, base)
            actual = width > 0 and value % base == last and result is not None and feed(target, encoded_complement(*result, base))
            assert feed(head['automaton'], encoded_complement(value, width, base)) == actual
            checked += 1
    return {'complete_inverse_equivalences': summaries, 'integer_core_language_controls': checked}


def verify_quaternary_obstruction(saved):
    base, alphabet = 4, 21
    target = {'rows': [[0]*16+[1]*5, [-1]*alphabet, [-1]*3+[0]+[-1]*17],
              'accepting': [1], 'start': 2}
    assert saved['base'] == base and saved['target'] == target
    assert saved['reverse_source_itinerary'] == [2, 1] and len(saved['stages']) == 2
    results, sizes = [], []
    for last, stage in zip((2, 1), saved['stages']):
        results.append(verify_core_stage(target, stage, base, last))
        target = stage['prepend_zero_inverse']['automaton']
        sizes.append(len(target['rows']))
    assert sizes == [21, 121]
    final = saved['overflowing_image_inverse']
    assert final['operation'] == 'L' and final['alpha'] == 0
    nfa = inverse_add(target, base, 'L', 0)
    result = equivalence(*nfa, final['automaton'], alphabet)
    assert final['counts'] == [len(nfa[0]), result['nonempty_nfa_subsets'], len(final['automaton']['rows'])] == [3, 2, 1]
    assert final['automaton'] == {'rows': [[-1]*alphabet], 'accepting': [], 'start': 0}
    assert saved['last_inverse_empty'] is True
    return {'core_inverse_stages': results, 'reduced_source_languages': sizes,
            'unrestricted_L0_inverse': result, 'image_intersection_empty': True}


def verify_exact_two_guard_batches(batches):
    assert [batch['base'] for batch in batches] == [4, 6]
    results = []
    for batch in batches:
        base = batch['base']
        size, rows = base*base+base+1, []
        for depth in range(2):
            row = [-1]*size
            row[base-1] = depth+1
            rows.append(row)
        row = [-1]*size
        for high in range(base):
            row[base-2+base*high] = 3
        row[base*base+1+base-2] = 4
        target = {'rows': rows+[row, [3]*(base*base)+[4]*(base+1), [-1]*size],
                  'accepting': [4], 'start': 0}
        assert batch['target'] == target
        result = verify_core_stage(target, batch['stage'], base, base//2)
        assert not batch['stage']['prepend_zero_inverse']['automaton']['accepting']
        results.append({'base': base, **result, 'empty': True})
    return results


def verify_controls(rows):
    expected = [
        (4, [9, 2], [[26, 3, 0], [1, 2, 1]], 'actual_image_one_guard_absorption'),
        (6, [14, 2], [[135, 3, 0], [29, 2, 1]], 'actual_image_one_guard_absorption'),
        (4, [29, 3], [[106, 4, 0], [9, 3, 1]], 'endpoint_admissible_source_one_two_absorption'),
        (6, [13, 3], [[211, 4, 0], [1658, 5, 0], [21981, 6, 0], [1693, 5, 1]], 'actual_image_one_two_three_absorption'),
        (4, [3338, 6], [[1, 1, 3]], 'three_guards_then_last_one'),
        (6, [41493, 6], [[1, 1, 3]], 'three_guards_then_last_one'),
        (2, [6, 4], [[1, 1, 2]], 'zero_ending_source_outside_obstruction_domain'),
        (4, [44, 4], [[1, 1, 2]], 'zero_ending_source_outside_obstruction_domain'),
        (6, [138, 4], [[1, 1, 2]], 'zero_ending_source_outside_obstruction_domain'),
    ]
    assert [(row['base'], row['source'], row['normalized_orbit'], row['role']) for row in rows] == expected
    steps = 0
    for row in rows:
        value, width = row['source']
        if row['role'] == 'zero_ending_source_outside_obstruction_domain':
            assert value % row['base'] == 0
        for following in row['normalized_orbit']:
            result = raw_core(value, width, row['base'])
            assert result is not None
            value, width, guards = normalize(*result, row['base'])
            assert [value, width, guards] == following
            steps += 1
    return {'literal_core_maps': steps, 'actual_image_one_guard_counterexamples': [4, 6],
            'endpoint_filter_alone_insufficient': True,
            'zero_ending_two_guard_last_one_counterexamples': [2, 4, 6],
            'base_six_image_one_two_three_absorption_realized': True}


def verify_cycle_consequence():
    # State2 means a digit-two image not entered from digit one; state12 records that entry.
    graph = {'1': [('1', 1), ('12', 1)], '12': [('3', 1)],
             '2': [('1', -1), ('2', -1), ('3', -1), ('3', 1)], '3': []}
    cycles = []
    def walk(start, vertex, visited, labels):
        for target, bound in graph[vertex]:
            if target == start:
                cycles.append((tuple(visited), tuple(labels+[bound])))
            elif target not in visited:
                walk(start, target, visited+[target], labels+[bound])
    for state in graph:
        walk(state, state, [state], [])
    assert cycles == [(('1',), (1,)), (('2',), (-1,))]
    return {'possible_recurrent_endpoint_components': [['1'], ['2']],
            'width_change': ['exactly +1 at each digit-one step', 'at most -1 at each absorbing digit-two step'],
            'all_normalized_cycles_excluded': True, 'infinite_plateau_excluded': False}


def validate(data, check_hashes=True):
    verify_contract(data)
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT/CHECKPOINT).read_text()))
    assert preserved == 1019
    assert set(data['source_hashes']) == BOUND_FILES
    if check_hashes:
        for name, expected in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    return {'status': 'passed', 'preserved_non_overview_bindings': preserved,
            'imports_new_producer_arithmetic': False,
            'symbolic_even_carries': verify_carry_table(data),
            'quaternary_image_obstruction': verify_quaternary_obstruction(data['quaternary_obstruction']),
            'exact_two_guard_batches': verify_exact_two_guard_batches(data['two_guard_batches']),
            'finite_controls': verify_controls(data['finite_controls']),
            'cycle_consequence': verify_cycle_consequence(),
            'exact_two_guard_obstruction_source_last_digit': data['exact_two_guard_obstruction_source_last_digit'],
            **{key: data[key] for key in TRUE_CLAIMS+FALSE_CLAIMS}}


def main():
    path = 'results/even_core_absorption_certificate.json.gz'
    result = validate(json.loads(gzip.decompress((ROOT/path).read_bytes())))
    result['certificate'] = path
    result['certificate_sha256'] = sha256((ROOT/path).read_bytes()).hexdigest()
    (ROOT/'results/even_core_absorption_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
