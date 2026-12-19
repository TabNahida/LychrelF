"""Independent finite carry certificate for the unbounded S-depth obstruction."""
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/center_padding_checkpoint_verification.json'
CHECKPOINT_SHA = 'd16b0745cce38d2dfbd1b7d871aa47380bc08061bb2de1f874d6f41889623e62'
BOUND_FILES = {
    CHECKPOINT, 'lychrelf/auxiliary_growth_returns.py',
    'scripts/auxiliary_growth_returns.cpp', 'scripts/certify_auxiliary_growth_returns.py',
    'scripts/validate_auxiliary_growth_returns.py', 'docs/auxiliary-growth-returns.md',
    'tests/test_auxiliary_growth_returns.py', 'tests/test_auxiliary_growth_returns_validation.py',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py',
}
S = (16, 23, 9)
T = tuple(product((7, 16), (23, 32), (0, 9)))


def predecessor_columns(state, output):
    """Solve for the input sum, independently of forward symbol enumeration."""
    c, d, e, f, pending = state
    low = output-pending
    if not 0 <= low < 19:
        return []
    result = []
    for cc, dd, ee, ff in product((0, 1), repeat=4):
        total = low-e+19*ee
        numerator = total-c-dd+19*(cc+d)
        if numerator % 2:
            continue
        symbol = numerator//2
        u, v, high = symbol+c-19*cc, symbol+dd-19*d, total+ff-19*f
        if 0 <= symbol <= 36 and all(0 <= digit < 19 for digit in (u, v, high)):
            assert u+v == total
            result.append(((cc, dd, ee, ff, high), symbol))
    return result


def paths(output):
    current = {((0, 0, 1, carry, carry), ()) for carry in (0, 1)}
    for symbol in output:
        current = {(target, prefix+(value,)) for state, prefix in current
                   for target, value in predecessor_columns(state, symbol)}
    return sorted(current)


def verify_preimages(record):
    assert record['Q_image_intersection_T_only_S'] is True
    assert record['preimage_S_prefixes_exactly_T_as_necessary_paths'] is True
    assert record['source_width_five_cannot_output_T'] is True
    assert record['unclosed_paths_used_as_sufficiency'] is False
    assert [tuple(row['output_prefix']) for row in record['source_width_at_least_six']] == list(T)
    for row in record['source_width_at_least_six']:
        rebuilt = paths(row['output_prefix'])
        expected = [{'state': list(state), 'input_prefix': list(word)} for state, word in rebuilt]
        assert row['paths'] == expected
        if tuple(row['output_prefix']) == S:
            assert len(rebuilt) == 16 and {word for _, word in rebuilt} == set(T)
        else:
            assert not rebuilt
    prefixes = list(product((7, 16), (23, 32)))
    assert [tuple(row['output_first_two_pairs']) for row in record['source_width_five_central_closure']] == prefixes
    closures_checked = 0
    for row in record['source_width_five_central_closure']:
        previous = paths(row['output_first_two_pairs'])
        assert row['paths_after_two'] == len(previous)
        expected = []
        for state, word in previous:
            c, d, e, f, pending = state
            for center in range(19):
                z = 2*center+c-19*d
                y = 2*z+e-19*f
                if 0 <= z < 19 and 0 <= y < 19:
                    expected.append({'state': list(state), 'input_prefix': list(word),
                                     'center_digit': center, 'last_output_pair': y+pending})
        assert row['closures'] == expected
        possible = sorted({item['last_output_pair'] for item in expected})
        assert row['possible_last_pairs'] == possible
        assert not set(possible) & {0, 9}
        closures_checked += len(expected)
    return {'unbounded_source_width_necessary_paths': 16,
            'width_five_exact_center_closures': closures_checked,
            'unfilled_paths_used_as_sufficiency': False}


def digits(value, width):
    out = []
    for _ in range(width):
        value, digit = divmod(value, 19)
        out.append(digit)
    assert value == 0
    return out


def rev(value, width):
    output = 0
    for digit in digits(value, width):
        output = 19*output+digit
    return output


def step(value, width):
    first = value+rev(value, width)
    return None if first >= 19**width else (first+rev(first, width)+1, width+1)


def realize(pattern, center, width):
    low = [min(s, 18) for s in pattern]
    high = [s-d for s, d in zip(pattern, low)]
    word = high+digits(center, width)[::-1]+low[::-1]
    value = 0
    for digit in word:
        value = 19*value+digit
    return value, len(word)


def prefix(state, pairs):
    value, width = state
    assert 2*pairs <= width
    word = digits(value, width)
    return tuple(word[i]+word[-i-1] for i in range(pairs))


def code(state):
    value, width = state
    radial = list(prefix(state, width//2))
    if width % 2:
        radial.append(digits(value, width)[width//2])
    return sum(symbol*37**i for i, symbol in enumerate(radial))


def decode(value, width):
    radial = []
    for _ in range(width//2):
        value, digit = divmod(value, 37)
        radial.append(digit)
    assert 0 <= value < (19 if width % 2 else 1)
    return realize(radial, value, width % 2)


def verify_constants(rows):
    assert [tuple(row['input_prefix']) for row in rows] == list(T)
    for row in rows:
        pattern = row['input_prefix']
        a = sum(s*19**i for i, s in enumerate(pattern))
        b = sum(s*19**i for i, s in enumerate(reversed(pattern)))
        assert row['A'] == a and row['B'] == b and 0 <= a < 19**3 and 0 <= b < 19**3
        assert a+rev(b, 3)+1 == row['low_carry']*19**3+row['low_output']
        assert b+rev(a, 3) == 19*row['high_output']+row['high_remainder']
        assert row['low_carry'] == int(pattern[-1] == 9)
        assert row['high_remainder'] == int(pattern[-1] == 0)
        for e in (0, 1):
            assert 0 <= b+e < 19**3
            assert rev(b+e, 3) == rev(b, 3)+361*e
            low = row['low_output']+361*e
            assert 0 <= low < 19**3
            assert prefix((low+19**4*row['high_output'], 7), 3) == (16, 23, 9+e)
    return {'all_eight_blocks_reconstructed': True, 'both_overflow_branches_checked': True}


def literal_controls(record):
    branches = [0, 0]
    merge = failed = 0
    for width in range(4):
        power = 19**width
        for center in range(power):
            e, h = divmod(center+rev(center, width), power)
            for pattern in T:
                result = step(*realize(pattern, center, width))
                assert result and prefix(result, 3) == (16, 23, 9+e)
                inner = result[0]//19**3 % 19**(width+1)
                expected = h+rev(h, width)+e*power+(1 if pattern[-1] == 9 else power)
                assert inner == expected
                branches[e] += 1
            z = step(center, width)
            if z is None:
                continue
            f = (z[0]+power-1, z[1])
            following = step(*f)
            if following is None:
                failed += 1
            else:
                assert prefix(f, f[1]//2) == prefix(z, z[1]//2)
                if f[1] % 2:
                    assert digits(f[0], f[1])[f[1]//2] == digits(z[0], z[1])[z[1]//2]
                assert following == step(*z)
                merge += 1
    assert record['T_identity_controls'] == sum(branches) == 57920
    assert record['T_identity_branch_counts'] == branches
    assert record['literal_center_width_range'] == [0, 3]
    assert record['shift_defined_controls'] == merge and record['shift_failed_controls'] == failed
    return {'literal_T_identity_controls': sum(branches), 'shift_defined': merge, 'shift_failed': failed,
            'random_temporal_claim_used_as_proof': False}


def verify_search(rows):
    assert [row['width'] for row in rows] == list(range(11))
    assert [row['maximum_blocks'] for row in rows] == [12]*9+[3]*2
    total = edges = 0
    for row in rows:
        width = row['width']
        count = 37**(width//2)*19**(width % 2)
        assert row['radial_centers'] == count
        failures = row['failure_counts_by_step']
        assert len(failures) == 6*row['maximum_blocks'] and all(n >= 0 for n in failures)
        assert [r['blocks'] for r in row['returns']] == list(range(1, row['maximum_blocks']+1))
        for ret in row['returns']:
            blocks, duration = ret['blocks'], ret['successful_maps']
            assert duration == 6*blocks
            assert ret['survivors'] == count-sum(failures[:duration])
            if width < 6*blocks:
                assert not ret['edges']
            assert len(ret['edges']) == len({r[0] for r in ret['edges']})
            for source, target, mask in ret['edges']:
                assert 0 <= source < count and 0 <= target < count
                state, actual_mask = decode(source, width), 0
                for elapsed in range(1, duration+1):
                    state = step(*state)
                    assert state is not None
                    if elapsed % 6 == 0 and elapsed < duration:
                        k = elapsed//6
                        if prefix(state, 3*k) == S*k:
                            actual_mask |= 1 << (k-1)
                assert mask == actual_mask and prefix(state, 3*blocks) == S*blocks
                residual = (state[0]//19**(3*blocks) % 19**width, width)
                assert code(residual) == target
                edges += 1
        total += count
    assert total == 107868377 and edges == 6332
    return {'reported_inputs': total, 'all_reported_edges_replayed': edges,
            'independent_second_census_of_all_nonedges': False}


def verify_examples(rows):
    assert [r['blocks'] for r in rows] == [2, 3]
    for row in rows:
        width, value, blocks = row['source_width'], row['source_value'], row['blocks']
        assert code((value, width)) == row['source_radial_code']
        state = (value, width)
        assert len(row['six_map_factorization']) == blocks
        for i, target in enumerate(row['six_map_factorization'], 1):
            for _ in range(6):
                state = step(*state)
                assert state is not None
            assert prefix(state, 3) == S
            residual = (state[0]//19**3 % 19**width, width)
            assert target['maps'] == 6*i and target['residual_width'] == width
            assert target['residual_value'] == residual[0] and target['radial_code'] == code(residual)
            state = residual
        literal = (value, width)
        for _ in range(6*blocks):
            literal = step(*literal)
            assert literal is not None
        assert literal == (row['final_value'], row['final_width'])
        assert prefix(literal, 3*blocks) == S*blocks
    return {'longer_edges_checked': 2, 'literal_six_map_factors_checked': 5}


def validate(data, controls=True, hashes=True):
    assert data['schema'] == 'auxiliary-growth-returns-v1'
    assert data['base'] == 19 and data['map'] == 'Q'
    assert tuple(data['padding']) == S and [tuple(t) for t in data['preimage_triples']] == list(T)
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1127
    assert set(data['source_hashes']) == BOUND_FILES
    if hashes:
        for name, expected in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    for key in ('uniform_stationary_S_depth_bound_proved', 'all_finite_width_S_growth_cycles_excluded',
                'longer_S_growth_returns_factor_six_map_returns', 'all_reported_edges_independently_replayed'):
        assert data[key] is True
    for key in ('arbitrary_Q_orbit_termination_asserted', 'other_growth_structures_excluded',
                'ordinary_lychrel_existence_asserted', 'finite_search_used_as_unbounded_proof',
                'independent_second_census_of_all_nonedges'):
        assert data[key] is False
    assert data['growth_path_total_blocks_bound'] == 'floor(source_width/6)'
    result = {'status': 'auxiliary_growth_returns_independently_verified' if controls else 'auxiliary_growth_returns_structural_checks_passed',
              'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
              'preserved_non_overview_bindings': 1127, 'imports_producer_arithmetic': False,
              'preimages': verify_preimages(data['preimage_proof']),
              'block_constants': verify_constants(data['block_constants']),
              'longer_return_examples': verify_examples(data['longer_return_examples']),
              'all_finite_width_S_growth_cycles_excluded': True,
              'arbitrary_Q_orbit_termination_asserted': False,
              'ordinary_lychrel_existence_asserted': False,
              'one_fixed_finite_seed_infinite_survival_asserted': False}
    if controls:
        result['literal_controls'] = literal_controls(data['literal_controls'])
        result['search'] = verify_search(data['search_rows'])
        assert data['search_total_inputs'] == result['search']['reported_inputs']
        assert data['search_total_edges'] == result['search']['all_reported_edges_replayed']
    return result


def main():
    name = 'results/auxiliary_growth_returns_certificate.json.gz'
    result = validate(json.loads(gzip.decompress((ROOT/name).read_bytes())))
    result.update(certificate=name, certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/auxiliary_growth_returns_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
