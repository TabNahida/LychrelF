"""Independently rebuild every obstruction layer and replay a literal entry four."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_single_critical_depth import independent_root, integer_columns

CHECKPOINT = 'results/periodic_checkpoint_verification.json'
CHECKPOINT_SHA = 'd0b5b6106baafa716a9a7840fa93463c2beb4ae2879e1a311f6d18bdb4b8a68f'
CERTIFICATE = 'results/odd_higher_valuation_entries_certificate.json.gz'
REPORT = 'results/odd_higher_valuation_entries_validation.json'
BOUND_FILES = {CHECKPOINT,
    'lychrelf/odd_higher_valuation_entries.py', 'scripts/certify_odd_higher_valuation_entries.py',
    'scripts/validate_odd_higher_valuation_entries.py', 'tests/test_odd_higher_valuation_entries.py',
    'docs/odd-higher-valuation-entries.md', 'lychrelf/odd_auxiliary_growth.py',
    'lychrelf/auxiliary_stationary_rays.py', 'lychrelf/stationary_arithmetic_classification.py',
    'lychrelf/stationary_plateau_buffers.py', 'docs/odd-interval-pulses.md',
    'results/odd_interval_pulses_certificate.json.gz', 'results/odd_interval_pulses_validation.json',
    'scripts/validate_odd_single_critical_depth.py', 'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py'}


def check_scope(data):
    """The certificate and validation report use the same narrowly proved scope."""
    expected = {'schema': 'odd-higher-valuation-entries-v1', 'base': 3507,
                'pair_count': 696, 'critical_count': 1, 'valuation_b_plus_5': 3,
                'critical_phase': 681, 'initial_width_scope': 'n>=1392',
                'entry_time_bound_conditional_on_entry': 4, 'sharp_for_this_base': True,
                'witness_initial_width': 1393, 'witness_first_entry_time': 4,
                'fifth_avoiding_prefix_language_empty': True,
                'fourth_avoiding_prefix_language_nonempty': True,
                'all_trajectories_enter_S_asserted': False,
                'uniform_nu_three_bound_asserted': False,
                'short_width_entry_bound_asserted': False,
                'global_minimum_witness_width_asserted': False,
                'arbitrary_Q_termination_asserted': False,
                'ordinary_lychrel_existence_asserted': False}
    for key, value in expected.items():
        assert type(data[key]) is type(value) and data[key] == value, key
    return expected


def pulse(stationary, refs, size):
    heights = [0]*697
    for j in range(682-size, 682):
        heights[j] = (2*refs[681][0]-1)*(-1)**(681-j)
    return [x+1753*(heights[j]+heights[j+1]) for j, x in enumerate(stationary)]


def verify_product(record, stationary, refs, size, depth, terminal_phase):
    assert (record['interval_length'], record['inverse_depth'], record['first_empty_phase']) == (size, depth, terminal_phase)
    output = pulse(stationary, refs, size)
    assert record['required_output_word'] == output
    rows = [tuple(row) for row in record['row_states']]
    assert len(rows) == len(set(rows))
    for row in rows:
        assert len(row) == 5 and all(type(v) is int for v in row)
        assert all(v in (0, 1) for v in row[:4]) and 0 <= row[4] < 3507
    encoded = record['stack_rows']
    assert len(encoded) == len({tuple(row) for row in encoded})
    assert all(len(stack) == depth and all(type(i) is int and 0 <= i < len(rows) for i in stack)
               for stack in encoded)
    assert {i for stack in encoded for i in stack} == set(range(len(rows)))
    stacks = [tuple(rows[i] for i in stack) for stack in encoded]
    layers = record['layers']
    assert len(layers) == terminal_phase+1
    used = set()
    def saved(index):
        ids = layers[index]
        assert all(type(i) is int and 0 <= i < len(stacks) for i in ids)
        assert len(ids) == len(set(ids))
        used.update(ids)
        return [stacks[i] for i in ids]
    states = set(product(((0,0,1,0,0), (0,0,1,1,1)), repeat=depth))
    assert saved(0) == sorted(states)
    counts = [len(states)]
    for j in range(terminal_phase):
        assert states
        following = set()
        for stack in states:
            paths = [((), output[j])]
            for state in stack:
                paths = [(prefix+(target,), symbol) for prefix, y in paths
                         for symbol, target in integer_columns(3507, state, y)]
            following.update(target for target, _ in paths)
        states = following
        assert saved(j+1) == sorted(states), (size, depth, j+1)
        counts.append(len(states))
    assert not states and record['layer_counts'] == counts
    assert used == set(range(len(stacks)))
    integer_columns.cache_clear()
    return {'interval_length': size, 'inverse_depth': depth, 'first_empty_phase': terminal_phase,
            'layers_compared': len(layers), 'state_occurrences': sum(counts),
            'maximum_layer_states': max(counts), 'distinct_row_states': len(rows),
            'distinct_stacks': len(stacks)}


def digit_addition(word, carry):
    result = []
    for low, high in zip(word, reversed(word)):
        carry, digit = divmod(low+high+carry, 3507)
        result.append(digit)
    return result, carry


def verify_witness(record, stationary, refs):
    assert record['first_entry_time'] == 4 and record['initial_width'] == 1393
    prefixes, paths = record['source_to_target_prefixes'], record['carry_paths']
    assert len(prefixes) == 5 and all(len(word) == 696 for word in prefixes)
    assert prefixes[-1] == stationary and prefixes[-2] == pulse(stationary, refs, 1)
    assert all(prefix != stationary for prefix in prefixes[:-1])
    assert len(paths) == 4
    for row, path in enumerate(paths):
        assert len(path) == 697 and path[0] in ([0,0,1,0,0], [0,0,1,1,1])
        for j, (q, target) in enumerate(zip(path, path[1:])):
            assert len(q) == len(target) == 5
            for state in (q, target):
                assert all(type(v) is int for v in state)
                assert all(v in (0,1) for v in state[:4]) and 0 <= state[4] < 3507
            choices = integer_columns(3507, tuple(q), prefixes[row+1][j])
            assert (prefixes[row][j], tuple(target)) in choices
    terminal = [path[-1] for path in paths]
    assert terminal == [[0,0,0,0,826], [0,0,1,1,871], [1,0,0,0,1], [0,0,1,0,0]]
    expected_centers = [[232], [928,826], [2,2,871], [1747,8,1747,1], [3497,3,4,3497,0]]
    assert record['center_stages'] == expected_centers
    for j, (a,d,e,f,p) in enumerate(terminal):
        first, carry = digit_addition(expected_centers[j], a)
        assert carry == d
        second, carry = digit_addition(first, e)
        assert carry == f and second+[p] == expected_centers[j+1]
    stages = record['literal_digit_stages']
    assert len(stages) == 5
    low = [min(x, 3506) for x in prefixes[0]]
    assert stages[0] == low+[232]+[x-y for x, y in zip(prefixes[0], low)][::-1]
    flags = []
    for j, digits in enumerate(stages):
        assert len(digits) == 1393+j and all(type(x) is int and 0 <= x < 3507 for x in digits)
        radial = [digits[k]+digits[-k-1] for k in range(696)]
        assert radial == prefixes[j] and digits[696:len(digits)-696] == expected_centers[j]
        flags.append(radial == stationary)
        if j < 4:
            first, carry = digit_addition(digits, 0)
            assert carry == 0
            second, carry = digit_addition(first, 1)
            assert second+[carry] == stages[j+1]
    assert flags == record['prefix_flags'] == [False, False, False, False, True]
    integer_columns.cache_clear()
    return {'literal_maps': 4, 'literal_digit_stages': 5, 'literal_source_width': 1393,
            'witness_raw_prefix_columns': 2784, 'center_addition_columns': 20,
            'literal_addition_columns': 11156}


def verify_data(data):
    check_scope(data)
    refs, stationary = independent_root(3507)
    assert len(stationary) == 696
    assert [j for j, (a,d,k) in enumerate(refs) if a == d and k == 1753] == [681]
    assert (3507+5) % 16 == 8
    expected = [list((a,d,1-a,1-d,k)) for a,d,k in refs]+[[0,0,1,1,1]]
    assert data['stationary_states'] == expected and data['stationary_word'] == stationary
    for j, symbol in enumerate(stationary):
        assert (symbol, tuple(expected[j+1])) in integer_columns(3507, tuple(expected[j]), symbol)
    assert len(data['empty_products']) == 3
    summaries = [verify_product(record, stationary, refs, *case)
                 for record, case in zip(data['empty_products'], ((2,2,686), (3,3,684), (1,4,692)))]
    witness = verify_witness(data['literal_witness'], stationary, refs)
    return {'empty_products': 3, 'complete_product_layers_compared': sum(r['layers_compared'] for r in summaries),
            'complete_product_state_occurrences': sum(r['state_occurrences'] for r in summaries),
            'complete_product_columns': sum(r['first_empty_phase'] for r in summaries),
            'product_summaries': summaries, **witness,
            'all_saved_reachable_layers_compared': True,
            'imports_new_producer_arithmetic': False,
            'exploratory_census_used_as_proof': False}


def main():
    raw = (ROOT/CERTIFICATE).read_bytes()
    data = json.loads(gzip.decompress(raw))
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == data['preserved_non_overview_bindings'] == 3544
    assert set(data['source_hashes']) == BOUND_FILES
    for name, digest in data['source_hashes'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    prior = json.loads((ROOT/'results/odd_interval_pulses_validation.json').read_text())
    assert prior['status'] == 'odd_interval_pulses_independently_verified'
    assert prior['certificate_sha256'] == sha256((ROOT/'results/odd_interval_pulses_certificate.json.gz').read_bytes()).hexdigest()
    metrics = verify_data(data)
    report = {'status': 'odd_higher_valuation_entries_independently_verified',
              'certificate': CERTIFICATE, 'certificate_sha256': sha256(raw).hexdigest(),
              'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
              'preserved_non_overview_bindings': 3544, **check_scope(data), **metrics}
    check_scope(report)
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
