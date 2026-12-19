#!/usr/bin/env python3
"""Independent literal arithmetic and block-carry checks for base-nineteen padding.

The producer's arithmetic is deliberately not imported. Complete growth replay
uses both independently written C++ programs, compares every reported edge,
and rebuilds the finite relation's graph statistics in Python.
"""
import argparse
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/center_checkpoint_verification.json'
CHECKPOINT_SHA = 'f9fca08a7ad85deaef5ebccddf9ba48a8c53464d8379bb8c533a7c70a23cee57'
BOUND_FILES = {
    CHECKPOINT, 'docs/nineteen-center-padding.md',
    'lychrelf/nineteen_center_padding.py',
    'scripts/certify_nineteen_center_padding.py',
    'scripts/validate_nineteen_center_padding.py',
    'scripts/nineteen_center_growth_search.cpp',
    'scripts/verify_nineteen_center_growth.cpp',
    'tests/test_nineteen_center_padding.py',
    'tests/test_nineteen_center_padding_validation.py',
    'lychrelf/center_growth_constraints.py',
    'tests/test_center_growth_constraints.py',
    'scripts/probe_center_growth_constraints.py',
    'results/center_growth_constraints_diagnostics.json',
    'lychrelf/eventual_temporal_buffers.py',
    'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py',
}
HEADS = [list(map(int, row.split(','))) for row in (
    '16,27,27,19,21,27,15,13,22,21,12,11,8,12,23,13,36',
    '16,33,35,20,8,23,30,22,16,12,12,11,20,23,15,18,27')]
TAIL, PADDING = [20, 13, 27], [16, 23, 9]
ALPHA = [list(map(int, row.split(','))) for row in (
    '17,8,9,1,3,9,16,13,3,3,13,11,8,12,4,14,17',
    '17,14,17,2,9,4,12,4,17,12,12,11,1,5,16,18,8')]
V_HEADS = [list(map(int, row.split(','))) for row in (
    '18,14,4,13,8,11,12,2,4,14,15,8,3,1,9,9,17',
    '9,0,16,4,2,12,12,12,16,3,12,5,9,1,17,15,17')]
D_HEADS = [list(map(int, row.split(','))) for row in (
    '15,18,18,2,6,17,12,9,8,5,6,4,17,6,9,9,17',
    '15,11,16,4,18,9,5,8,14,6,6,5,4,9,13,0,18')]
J_HEADS = [list(map(int, row.split(','))) for row in (
    '9,4,16,10,9,6,17,3,7,6,7,8,13,18,6,2,18,17,15,1',
    '9,4,17,18,13,10,3,4,6,6,15,8,5,10,18,3,15,11,16,1')]


def digits(value, width):
    assert type(value) is int and 0 <= value < 19**width
    result = []
    for _ in range(width):
        value, digit = divmod(value, 19)
        result.append(digit)
    return result


def reversal(value, width):
    result = 0
    for digit in digits(value, width):
        result = 19*result+digit
    return result


def literal_p(value, width):
    first = value+reversal(value, width)+1
    return None if first >= 19**width else (first+reversal(first, width), width+1)


def literal_q(value, width):
    first = value+reversal(value, width)
    return None if first >= 19**width else (first+reversal(first, width)+1, width+1)


def literal_g(value, width):
    first = value+reversal(value, width)+1-19**width
    return None if first < 0 else (17*19**width+first+reversal(first, width), width+1)


def construct(pattern, center, width, split=0):
    # Fold a full most-significant-first word, independently of polynomial padding.
    low = [min(symbol, 18) if split == 0 else max(0, symbol-18) for symbol in pattern]
    high = [symbol-digit for symbol, digit in zip(pattern, low)]
    word = high+list(reversed(digits(center, width)))+list(reversed(low))
    value = 0
    for digit in word:
        value = 19*value+digit
    return value, len(word)


def prefix(value, width, length):
    word = digits(value, width)
    return [word[i]+word[-i-1] for i in range(length)]


def radial_decode(code, width):
    symbols = []
    for _ in range(width//2):
        code, symbol = divmod(code, 37)
        symbols.append(symbol)
    assert code < (19 if width % 2 else 1)
    return construct(symbols, code, width % 2)


def radial_code(value, width):
    word = digits(value, width)
    result, place = 0, 1
    for i in range(width//2):
        result += (word[i]+word[-i-1])*place
        place *= 37
    if width % 2:
        result += word[width//2]*place
    return result


def normalize(columns, carry=0):
    output, trace = [], []
    for column in columns:
        total = column+carry
        carry_out, digit = divmod(total, 19)
        trace.append([column, carry, digit, carry_out])
        output.append(digit)
        carry = carry_out
    return output, carry, trace


def independently_check_carry_induction():
    """Check the finite heads and closed carry states supporting arbitrary k."""
    assert normalize(TAIL, 1)[:2] == ([2, 14, 8], 1)
    assert normalize(list(reversed(TAIL)), 0)[:2] == ([8, 14, 1], 1)
    assert normalize(list(reversed(TAIL)), 1)[:2] == ([9, 14, 1], 1)
    for j in range(2):
        assert normalize(HEADS[j], 1)[:2] == (ALPHA[j], 1)
        assert normalize(list(reversed(HEADS[j])), 1)[:2] == (V_HEADS[j], 0)
        d_columns = [a+b for a, b in zip(ALPHA[j], reversed(V_HEADS[j]))]
        assert normalize(d_columns, 0)[:2] == (D_HEADS[j], 1-j)
        # D's first tail column consumes the head's carry. Every nonfinal
        # triple then closes at carry zero; the final last column differs.
        assert normalize([3, 28, 17], 1-j)[:2] == ([4-j, 9, 18], 0)
        assert normalize([3, 28, 17], 0)[:2] == ([3, 9, 18], 0)
        assert normalize([3, 28, 16], 0)[:2] == ([3, 9, 17], 0)
        assert normalize([3, 28, 16], 1-j)[:2] == ([4-j, 9, 17], 0)
        # V+reverse(alpha) has initial triple 16,9,4 and repeated 17,9,4.
        assert normalize([16, 28, 3], 0)[:2] == ([16, 9, 4], 0)
        assert normalize([17, 28, 3], 0)[:2] == ([17, 9, 4], 0)
        j_columns = [a+b for a, b in zip(V_HEADS[j], reversed(ALPHA[j]))]
        assert normalize(j_columns, 0)[:2] == (J_HEADS[j][2:-1], 1)
        assert J_HEADS[j][-1] == 1
        # Literal polynomial checks include both the single-block boundary
        # case and larger repetitions, supplementing the closed-state proof.
        for k in (1, 2, 3, 5, 7, 11, 32):
            pattern = HEADS[j]+TAIL*k
            width = len(pattern)
            u = sum(symbol*19**i for i, symbol in enumerate(pattern))
            v = sum(symbol*19**i for i, symbol in enumerate(reversed(pattern)))
            alpha = u+1-19**width
            assert digits(alpha, width) == ALPHA[j]+[2, 14, 8]*k
            assert digits(v, width) == [8, 14, 1]+[9, 14, 1]*(k-1)+V_HEADS[j]
            d = alpha+reversal(v, width)
            quotient, remainder = divmod(v+reversal(alpha, width), 19)
            assert remainder == 16
            assert digits(d, width) == D_HEADS[j]+[4-j, 9]+[18, 3, 9]*(k-1)+[17]
            assert digits(quotient, width) == [9, 4, 17]*(k-1)+J_HEADS[j]
            for e in (0, 1):
                assert reversal(v+e, width) == reversal(v, width)+e*19**(width-1)
                low, high = digits(d+e*19**(width-1), width), digits(quotient, width)
                assert [a+b for a, b in zip(low, reversed(high))] == HEADS[1-j]+TAIL*(k-1)+[20, 13, 26+e]
    return {'fixed_heads': 2, 'closed_repeating_carry_states_checked': True,
            'all_tail_counts_supported_by_carry_induction': True,
            'supplementary_literal_tail_counts': [1, 2, 3, 5, 7, 11, 32]}


def independent_literal_controls():
    controls, branch_counts = 0, [0, 0]
    for width in range(5):
        for code in range(37**(width//2)*19**(width % 2)):
            center, _ = radial_decode(code, width)
            e, h = divmod(center+reversal(center, width)+1, 19**width)
            expected = h+reversal(h, width)+(16+e)*19**width
            for phase, k, split in product(range(2), (1, 2, 3, 5), (0, 1)):
                pattern = HEADS[phase]+TAIL*k
                output, output_width = literal_p(*construct(pattern, center, width, split))
                assert output_width == width+2*len(pattern)+1
                assert prefix(output, output_width, len(pattern)) == HEADS[1-phase]+TAIL*(k-1)+[20, 13, 26+e]
                assert output//19**len(pattern) % 19**(width+1) == expected
                controls += 1
                branch_counts[e] += 1
    complementary, q_padding, q_branches = 0, 0, [0, 0]
    for width in range(4):
        modulus = 19**width
        for c in range(modulus):
            q_result = literal_q(c, width)
            g_result = literal_g(modulus-1-c, width)
            assert (q_result is None) == (g_result is None)
            if q_result is not None:
                assert q_result[0]+g_result[0] == 19*modulus-1
            complementary += 1
            e, h = divmod(c+reversal(c, width), modulus)
            for split in (0, 1):
                output, output_width = literal_q(*construct(PADDING, c, width, split))
                assert prefix(output, output_width, 3) == [16, 23, 9+e]
                assert output//19**3 % 19**(width+1) == h+reversal(h, width)+1+e*modulus
                q_padding += 1
                q_branches[e] += 1
    return {'all_k_identity_radial_controls': controls, 'all_k_identity_branch_counts': branch_counts,
            'radial_width_range': [0, 4], 'phases': [0, 1], 'tail_counts': [1, 2, 3, 5],
            'endpoint_splits_per_input': 2, 'literal_complement_controls': complementary,
            'q_padding_controls': q_padding, 'q_padding_branch_counts': q_branches,
            'literal_center_width_range': [0, 3], 'empty_center_included': True}


def independently_check_modular_filters():
    for c in range(18):
        current = c
        for _ in range(6):
            current = (4*current+1) % 18
        assert current == (10*c+15) % 18
        target = (current-48) % 18
        assert target == (10*c+3) % 18
        assert target % 2 == 1 and (target-c) % 9 == 3
    for c in range(360):
        value = c
        for step in range(6):
            value = ((4 if step % 2 == 0 else 40)*value+1) % 360
        assert value == (280*c+321) % 360
        target = 19*(value-102) % 360
        assert target == (280*c+201) % 360
        assert target % 40 == 1 and (target-c) % 9 == 3
        # The affine iterates and padding powers repeat modulo 360 after
        # a finite period. Test all residues of q modulo 6, plus q=6.
        for q in range(1, 7):
            evolved, padded = c, c
            for _ in range(q):
                evolved = (280*evolved+321) % 360
                padded = (19*padded+102) % 360
            if evolved == padded:
                assert q % 3 == 0 and c % 40 == 1 and c % 2 == 1
    return {'mod18_residues': 18, 'mod360_residues': 360,
            'cycle_length_required_divisor': 3, 'odd_width_target_mod40': 1,
            'even_width_radial_mod40_filter_asserted': False}


def check_growth_rows(rows):
    """Rebuild graph facts from all edges, without trusting C++ graph counters."""
    assert len(rows) == 9
    inputs = edges = 0
    for width, row in enumerate(rows):
        count = 37**(width//2)*19**(width % 2)
        assert row['width'] == width and row['count'] == count
        assert row['survive6'] == [1, 8, 16, 266, 515, 9657, 18827, 356938, 695165][width]
        pairs = row['edge_pairs']
        assert row['edges'] == len(pairs) == [0, 0, 0, 0, 0, 0, 8, 64, 124][width]
        assert pairs == sorted(pairs) and len({source for source, _ in pairs}) == len(pairs)
        assert all(0 <= source < count and 0 <= target < count for source, target in pairs)
        relation = dict(pairs)
        for source, target in pairs:
            assert source != target and target not in relation
            value, n = radial_decode(source, width)
            for _ in range(6):
                result = literal_q(value, n)
                assert result is not None
                value, n = result
            assert prefix(value, n, 3) == PADDING
            assert radial_code(value//19**3 % 19**width, width) == target
        assert row['cycles'] == 0 and row['cycle_nodes'] == []
        assert row['max_chain'] == int(bool(pairs))
        inputs += count
        edges += len(pairs)
    assert inputs == 2915361 and edges == 196
    return {'declared_inputs': inputs, 'all_declared_edges_replayed': edges,
            'graphs_acyclic': True, 'maximum_edge_chain': 1,
            'six_map_relation_only': True, 'eighteen_map_returns_excluded': False}


def replay_cpp_growth(rows):
    # At source width <=8, the last first addition uses width13. Every
    # stored result is below 2*19^13 < 19^14 < 2^64; powers also fit.
    assert 2*19**13 < 19**14 < 2**64
    checked = []
    with tempfile.TemporaryDirectory(prefix='nineteen-padding-validation-') as directory:
        for stem in ('nineteen_center_growth_search', 'verify_nineteen_center_growth'):
            executable = str(Path(directory)/stem)
            subprocess.run(['g++', '-O2', '-std=c++17', str(ROOT/'scripts'/f'{stem}.cpp'), '-o', executable], check=True)
            completed = subprocess.run([executable], text=True, capture_output=True, check=True)
            actual = [json.loads(line) for line in completed.stdout.splitlines()]
            assert len(actual) == len(rows)
            for expected, result in zip(rows, actual):
                assert {key: expected[key] for key in result} == result
            checked.append(stem)
    return {'programs': checked, 'every_input_replayed_by_both_programs': True,
            'inputs_per_program': 2915361, 'edge_pairs_agree': 196,
            'uint64_maximum_power': str(19**14), 'uint64_safety_checked': True}


def verify_contract(data):
    assert data['schema'] == 'nineteen-center-padding-v1' and data['base'] == 19
    assert data['heads'] == HEADS and data['tail'] == TAIL and data['padding'] == PADDING
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == 1105
    for key in ('all_tail_counts_proved', 'all_finite_center_widths_including_zero',
                'all_legal_exterior_digit_splits', 'two_branch_identity_proved',
                'Q_distinct_from_P', 'G_Q_complement_conjugacy_with_identical_domains',
                'growth_cycle_sufficient_for_infinite_compressed_plateau'):
        assert data[key] is True, key
    for key in ('padding_source_domain_equivalence', 'growth_cycle_found',
                'one_fixed_finite_seed_infinite_survival_asserted',
                'ordinary_lychrel_existence_asserted', 'canonical_family_termination_proved',
                'solver_unsat_used_as_mathematical_proof', 'unknown_used_as_exclusion'):
        assert data[key] is False, key


def verify_normalization(record, columns, carry):
    output, final, trace = normalize(columns, carry)
    assert record == {'coefficients': list(columns), 'initial_carry': carry,
                      'digits': output, 'carries': [carry]+[row[-1] for row in trace],
                      'final_carry': final}


def verify_carry_tables(record):
    assert record['digit_order'] == 'least_significant_first'
    assert record['finite_samples_used_as_all_k_proof'] is False
    assert record['all_k_proof_basis'] == 'finite head tables and returning carry states; document Section 3'
    assert len(record['heads']) == 2
    for j, row in enumerate(record['heads']):
        assert row['phase'] == j and row['alpha_head'] == ALPHA[j]
        assert row['V_head'] == V_HEADS[j] and row['D_head'] == D_HEADS[j]
        assert row['first_tail_digit'] == 4-j and row['J_end'] == J_HEADS[j]
        verify_normalization(row['U_head_normalization'], HEADS[j], 1)
        verify_normalization(row['V_head_normalization'], list(reversed(HEADS[j])), 1)
        verify_normalization(row['D_head_addition'], [a+b for a, b in zip(ALPHA[j], reversed(V_HEADS[j]))], 0)
        verify_normalization(row['J_head_addition'], [a+b for a, b in zip(V_HEADS[j], reversed(ALPHA[j]))], 0)
    repeated = {
        'U_tail': (TAIL, 1), 'V_first_tail': (list(reversed(TAIL)), 0),
        'V_repeated_tail': (list(reversed(TAIL)), 1), 'D_repeated_tail': ([3, 28, 17], 0),
        'D_final_tail': ([3, 28, 16], 0), 'J_first_tail': ([16, 28, 3], 0),
        'J_repeated_tail': ([17, 28, 3], 0),
    }
    assert set(record['returning_block_computations']) == set(repeated)
    for name, (columns, carry) in repeated.items():
        verify_normalization(record['returning_block_computations'][name], columns, carry)
    assert len(record['finite_sanity_instances']) == 10
    for row, (phase, k) in zip(record['finite_sanity_instances'], product(range(2), (1, 2, 3, 5, 17))):
        pattern = HEADS[phase]+TAIL*k
        width = len(pattern)
        u = sum(symbol*19**i for i, symbol in enumerate(pattern))
        v = sum(symbol*19**i for i, symbol in enumerate(reversed(pattern)))
        alpha = u+1-19**width
        assert row == {'phase': phase, 'tail_count': k, 'pair_count': width,
                       'alpha': alpha, 'V': v, 'D': alpha+reversal(v, width),
                       'J': (v+reversal(alpha, width))//19}
    return independently_check_carry_induction()


def verify_q_constants(record):
    assert record == {'A': 3702, 'B': 6222, 'K': 6859, 'low_flank': 186,
                      'high_flank': 636, 'reversal_increment': 361,
                      'padding_source_domain_equivalence': False}
    a = sum(s*19**i for i, s in enumerate(PADDING))
    b = sum(s*19**i for i, s in enumerate(reversed(PADDING)))
    assert a == 3702 and b == 6222
    assert a+reversal(b, 3)+1 == 19**3+186 and b+reversal(a, 3) == 19*636
    for e in (0, 1):
        assert reversal(b+e, 3) == reversal(b, 3)+361*e
        assert prefix(186+361*e+19**4*636, 7, 3) == [16, 23, 9+e]
    return {'both_overflow_branches_verified': True, 'source_domain_equivalence': False}


def trace_record(digest, row):
    digest.update((json.dumps(row, separators=(',', ':'))+'\n').encode())


def verify_recorded_padding_controls(record):
    import random
    assert record['exhaustive_radial_maximum_width'] == 4
    assert record['tail_counts'] == [1, 2, 3, 5]
    assert record['exhaustive_total'] == 17032
    assert record['trace_digest_algorithm'] == 'sha256'
    assert len(record['exhaustive']) == 5
    digest = sha256()
    def check(phase, k, center, width, rng=None):
        pattern = HEADS[phase]+TAIL*k
        if rng is None:
            source = construct(pattern, center, width)
        else:
            low = [rng.randint(max(0, s-18), min(s, 18)) for s in pattern]
            high = [s-d for s, d in zip(pattern, low)]
            word = high+list(reversed(digits(center, width)))+list(reversed(low))
            value = 0
            for digit in word:
                value = 19*value+digit
            source = value, len(word)
        output, out_width = literal_p(*source)
        e, h = divmod(center+reversal(center, width)+1, 19**width)
        assert prefix(output, out_width, len(pattern)) == HEADS[1-phase]+TAIL*(k-1)+[20, 13, 26+e]
        assert output//19**len(pattern) % 19**(width+1) == h+reversal(h, width)+(16+e)*19**width
        trace_record(digest, [phase, k, center, width, *source, output, out_width, e])
        return e
    for width, row in enumerate(record['exhaustive']):
        count = 37**(width//2)*19**(width % 2)
        branches = [0, 0]
        for code in range(count):
            center, _ = radial_decode(code, width)
            for phase, k in product(range(2), (1, 2, 3, 5)):
                branches[check(phase, k, center, width)] += 1
        assert row == {'center_width': width, 'radial_centers': count, 'controls': 8*count,
                       'nonoverflow': branches[0], 'overflow': branches[1]}
    rng = random.Random(20261019)
    branches = [0, 0]
    for _ in range(1000):
        width = rng.randrange(129)
        center = rng.randrange(19**width)
        phase, k = rng.randrange(2), rng.randrange(1, 33)
        branches[check(phase, k, center, width, rng)] += 1
    assert record['random_controls'] == {'seed': 20261019, 'count': 1000,
        'maximum_center_width': 128, 'maximum_tail_count': 32,
        'arbitrary_exterior_digit_splits': True, 'nonoverflow': branches[0], 'overflow': branches[1]}
    assert record['trace_digest'] == digest.hexdigest()
    return {'exhaustive_controls': 17032, 'random_controls': 1000,
            'trace_digest_recomputed': digest.hexdigest()}


def verify_recorded_complement_controls(record):
    assert record['exhaustive_radial_maximum_width'] == 4 and record['total'] == 2129
    assert record['trace_digest_algorithm'] == 'sha256' and len(record['rows']) == 5
    digest = sha256()
    for width, row in enumerate(record['rows']):
        count = 37**(width//2)*19**(width % 2)
        branches = [0, 0]
        for code in range(count):
            c, _ = radial_decode(code, width)
            q, g = literal_q(c, width), literal_g(19**width-1-c, width)
            assert (q is None) == (g is None)
            if q is not None:
                assert q[0]+g[0] == 19**(width+1)-1
            output, output_width = literal_q(*construct(PADDING, c, width))
            e, h = divmod(c+reversal(c, width), 19**width)
            assert prefix(output, output_width, 3) == [16, 23, 9+e]
            assert output//19**3 % 19**(width+1) == h+reversal(h, width)+1+e*19**width
            branches[e] += 1
            trace_record(digest, [c, width, q, g, output, output_width, e])
        assert row == {'center_width': width, 'radial_centers': count,
                       'inner_Q_defined': branches[0], 'inner_Q_undefined_outer_defined': branches[1]}
    assert record['trace_digest'] == digest.hexdigest()
    return {'radial_conjugacy_and_padding_controls': 2129, 'trace_digest_recomputed': digest.hexdigest()}


def verify_eight_edges(rows):
    assert len(rows) == 8
    for row, original in zip(rows, product((20, 29), (4, 13), (27, 36))):
        complemented = [36-s for s in original]
        assert row['G_source_radial'] == list(original) and row['Q_source_radial'] == complemented
        assert row['G_target_residual_radial'] == [26, 12, 19]
        assert row['Q_target_residual_radial'] == [10, 24, 17]
        for pattern, operation, key, expected in (
            (original, literal_g, 'G_trajectory', TAIL+[26, 12, 19]),
            (complemented, literal_q, 'Q_trajectory', PADDING+[10, 24, 17]),
        ):
            state = construct(pattern, 0, 0)
            trajectory = [list(state)]
            for _ in range(6):
                state = operation(*state)
                assert state is not None
                trajectory.append(list(state))
            assert row[key] == trajectory and prefix(*state, 6) == expected
        # Concrete repeatability checks at several surrounding tail counts.
        # The proof for unbounded k is the independently checked carry identity.
        center, center_width = construct(original, 0, 0)
        for k in (1, 2, 5):
            state = construct(HEADS[0]+TAIL*k, center, center_width)
            for _ in range(6):
                state = literal_p(*state)
                assert state is not None
            assert prefix(*state, 17+3*(k+1)) == HEADS[0]+TAIL*(k+1)
            assert prefix(state[0]//19**(17+3*(k+1)) % 19**6, 6, 3) == [26, 12, 19]
    assert [10, 24, 17] not in [row['Q_source_radial'] for row in rows]
    return {'edges_replayed': 8, 'G_steps_replayed': 48, 'Q_steps_replayed': 48,
            'lifted_six_map_controls': 24, 'these_edges_form_cycle': False}


def verify_modular_filter(record):
    assert record == {
        'modulus': 18, 'Q_step_affine': [4, 1], 'Q_six_steps_affine': [10, 15],
        'S_digit_sum': 48, 'six_map_growth_edge_affine': [10, 3],
        'growth_targets_odd': True, 'growth_edge_increment_mod9': 3,
        'growth_cycle_length_required_divisor': 3,
        'same_center_q_block_return_required_q_divisor': 3,
        'same_center_q_block_return_requires_odd_center': True,
        'odd_width_modulus': 360, 'odd_width_Q_step_affine': [4, 1],
        'even_width_Q_step_affine': [40, 1], 'odd_width_Q_six_steps_affine': [280, 321],
        'odd_width_S_padding_affine': [19, 102], 'odd_width_growth_edge_affine': [280, 201],
        'odd_width_growth_target_mod40': 1, 'odd_width_same_center_return_mod40': 1,
        'even_width_radial_mod40_filter_asserted': False,
    }
    return independently_check_modular_filters()


def verify_growth_search(record, cpp_replay=True):
    for key, expected in (
        ('map', 'Q'), ('successful_maps_required', 6), ('output_padding_blocks', 1),
        ('maximum_center_width', 8), ('enumeration', 'all radial centers, canonical digit split'),
        ('code_radices', [37, 19]), ('total_inputs', 2915361), ('total_growth_edges', 196),
    ):
        assert record[key] == expected
    for key in ('larger_center_widths_excluded', 'other_return_durations_excluded',
                'eighteen_map_three_block_returns_excluded'):
        assert record[key] is False
    result = check_growth_rows(record['rows'])
    result['complete_input_replay'] = replay_cpp_growth(record['rows']) if cpp_replay else None
    result['all_declared_inputs_replayed'] = cpp_replay
    return result


def verify_solver_scope(record):
    assert record == json.loads((ROOT/'results/center_growth_constraints_diagnostics.json').read_text())
    assert record['schema'] == 'center-growth-constraints-diagnostics-v1'
    assert record['solver_unsat_used_as_mathematical_proof'] is False
    assert record['unknown_used_as_exclusion'] is False
    expected = [('senary', w) for w in (8, 12, 16, 20, 24, 32, 48, 64, 96)]
    expected += [('nineteen', w) for w in (0, 1, 2, 4, 6, 8, 10, 12, 16, 20, 24, 32)]
    assert [(q['family'], q['center_width']) for q in record['queries']] == expected
    for row in record['queries']:
        assert row['unsat_independently_certified'] is False
        assert row['sat_model_replayed'] is False
        assert row['status'] in ('unknown', 'unsat')
    for path, expected_hash in record['source_hashes'].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == expected_hash
    return {'queries_recorded': len(expected), 'solver_unsat_used_as_mathematical_proof': False,
            'unknown_used_as_exclusion': False, 'solver_rerun_in_validator': False}


def validate(data, controls=True, check_hashes=True, cpp_replay=True):
    verify_contract(data)
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT/CHECKPOINT).read_text()))
    assert preserved == 1105
    assert set(data['source_hashes']) == BOUND_FILES
    if check_hashes:
        for path, expected in data['source_hashes'].items():
            assert sha256((ROOT/path).read_bytes()).hexdigest() == expected, path
    result = {'status': 'structural_checks_passed', 'schema': data['schema'],
              'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
              'preserved_non_overview_bindings': preserved, 'imports_new_producer_arithmetic': False,
              'carry_induction': verify_carry_tables(data['carry_tables']),
              'q_block_constants': verify_q_constants(data['q_block_constants']),
              'eight_growth_edges': verify_eight_edges(data['eight_growth_edges']),
              'modular_filter': verify_modular_filter(data['modular_filter']),
              'solver_diagnostics': verify_solver_scope(data['solver_diagnostics']),
              'growth_search': verify_growth_search(data['growth_search'], cpp_replay and controls),
              'controls_replayed': controls, 'all_tail_counts_proved': True,
              'growth_cycle_found': False, 'ordinary_lychrel_existence_asserted': False,
              'one_fixed_finite_seed_infinite_survival_asserted': False,
              'solver_unsat_used_as_mathematical_proof': False}
    if controls:
        result['recorded_padding_controls'] = verify_recorded_padding_controls(data['padding_controls'])
        result['recorded_complement_controls'] = verify_recorded_complement_controls(data['complement_controls'])
        result['additional_literal_controls'] = independent_literal_controls()
        result['status'] = ('nineteen_center_padding_independently_verified' if cpp_replay
                            else 'nineteen_center_padding_partial_control_replay')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--skip-cpp', action='store_true', help='skip full input enumeration and report a partial replay')
    args = parser.parse_args()
    name = 'results/nineteen_center_padding_certificate.json.gz'
    data = json.loads(gzip.decompress((ROOT/name).read_bytes()))
    result = validate(data, cpp_replay=not args.skip_cpp)
    result.update({'certificate': name, 'certificate_sha256': sha256((ROOT/name).read_bytes()).hexdigest()})
    if not args.skip_cpp:
        (ROOT/'results/nineteen_center_padding_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
