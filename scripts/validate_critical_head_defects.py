"""Independently check the critical-head finite carry proof and literal data.

Neither producer arithmetic nor either producer transducer is imported.
Both local relations are inverted by enumerating all sixteen inward
carry quadruples and solving for the original opposite digit sum.
"""
from functools import lru_cache
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/transport_checkpoint_verification.json'
CHECKPOINT_SHA = '26e9af7d4f08a2276aa75f7a023d6abef7d872e0b1493084646c12920d7d12d6'
HEADS = {
    6: (4, 2),
    122: (119,126,111,141,82,77,88,66,109,146,72,96,171,144,75,91,60),
    140: (137,144,129,159,100,77,123,172,74,128,162,94,89,100,78,121,175,207,143,130,157,104,69),
}
BITS = tuple(product((0, 1), repeat=4))


def reversal(value, width, base):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = base*result+digit
    assert value == 0
    return result


def literal_q(value, width, base):
    first = value+reversal(value, width, base)
    if first >= base**width:
        return None
    return first+reversal(first, width, base)+1, width+1


def radial(value, width, length, base):
    return tuple(value//base**i % base+value//base**(width-1-i) % base for i in range(length))


@lru_cache(None)
def inverse_forward(base, state, required):
    a, c, alpha, beta, pending = state
    found = set()
    for aa, cc, al, be in BITS:
        twice = required-pending-a-cc+base*(aa+c)-alpha+base*al
        if twice % 2:
            continue
        source = twice//2
        low, high = source+a-base*aa, source+cc-base*c
        output_low = low+high+alpha-base*al
        output_high = low+high+be-base*beta
        if (0 <= source <= 2*base-2 and 0 <= low < base and 0 <= high < base
                and 0 <= output_low < base and 0 <= output_high < base):
            assert output_low+pending == required
            found.add((source, (aa, cc, al, be, output_high)))
    return frozenset(found)


@lru_cache(None)
def inverse_image(base, state, required):
    if state is None:
        return frozenset((1, top, 0, 0, required-top) for top in (0, 1)
                         if 0 <= required-top < base)
    alpha, beta, a, c, pending = state
    found = set()
    for aa, cc, al, be in BITS:
        twice = pending-a-cc+base*(aa+c)-alpha+base*al
        if twice % 2:
            continue
        source = twice//2
        low, high = source+a-base*aa, source+cc-base*c
        output_high = low+high+be-base*beta
        new_pending = required-output_high
        if (0 <= source <= 2*base-2 and 0 <= low < base and 0 <= high < base
                and 0 <= output_high < base and 0 <= new_pending < base):
            assert low+high+alpha-base*al == pending
            found.add((al, be, aa, cc, new_pending))
    return frozenset(found)


def accepted_center(base, state, middle):
    alpha, beta, a, c, pending = state
    if middle is not None:
        return any(al == be and aa == cc and new_pending == 0
                   for al, be, aa, cc, new_pending in inverse_image(base, state, middle))
    for source in range(base):
        first = 2*source+a-base*c
        if 0 <= first < base and 2*first+alpha-base*beta == pending:
            return True
    return False


def run_image(base, states, symbols):
    for required in symbols:
        states = frozenset(target for state in states for target in inverse_image(base, state, required))
    return states


def normalized(value):
    return json.loads(json.dumps(value))


def validate_constants(row):
    base, word = row['base'], HEADS[row['base']]
    length, block = len(word), base**len(word)
    assert tuple(row['pattern']) == word and row['pair_count'] == length
    u = sum(s*base**i for i, s in enumerate(word))
    v = sum(s*base**i for i, s in enumerate(reversed(word)))
    low = u+reversal(v+1, length, base)+1-block
    high, remainder = divmod(v+1+reversal(u, length, base), base)
    assert (row['U'], row['V'], row['D'], row['J']) == (u, v, low, high)
    assert 0 <= u < block and 0 <= v+1 < block
    assert 0 <= low < block//base and 0 <= high < block
    assert remainder == base-1 and v % base == high % base == word[-1] == base//2-1
    assert radial(high*base**(length+1)+low, 2*length+1, length, base) == word
    assert u+reversal(v, length, base)+1 == low+(base-1)*block//base
    assert v+reversal(u, length, base) == base*high+base-2


def validate_controls(row, constants):
    base, word = row['base'], HEADS[row['base']]
    cases = []
    for width in range(3):
        if width == 0:
            cases.append((0, 0))
        elif width == 1:
            cases.extend((v, 1) for v in range(base))
        else:
            cases.extend((min(s, base-1)+base*max(0, s-base+1), 2) for s in range(2*base-1))
    for width in (3, 4, 8, 17):
        power = base**width
        cases.extend((v, width) for v in sorted({0, 1, power//3, power//2, power-2, power-1}))
    counts = dict.fromkeys(('first_sum_does_not_overflow', 'critical_domain', 'second_sum_overflows'), 0)
    examples = {}
    length, block = len(word), base**len(word)
    for value, width in cases:
        power = base**width
        overflow, h = divmod(value+reversal(value, width, base), power)
        z = h+reversal(h, width, base)+1
        low, high = constants['D'], constants['J']
        if not overflow:
            branch = 'first_sum_does_not_overflow'
            low += (base-1)*block//base
            middle = (base-2)*power+z-1
        elif z < power:
            branch, middle = 'critical_domain', (base-1)*power+z
        else:
            branch, middle = 'second_sum_overflows', z-power
            high += 1
        predicted = high*base**(width+length+1)+middle*block+low
        for mirrored in (False, True):
            source = value*block
            for index, total in enumerate(word):
                digit = max(0, total-base+1) if mirrored else min(total, base-1)
                source += digit*base**index+(total-digit)*base**(width+2*length-1-index)
            actual = literal_q(source, width+2*length, base)
            assert actual == (predicted, width+2*length+1)
            assert (radial(*actual, length, base) == word) == (branch == 'critical_domain')
            counts[branch] += 1
        examples.setdefault(branch, {'source_value': value, 'source_width': width,
                                     'branch': branch, 'value': predicted, 'width': width+2*length+1,
                                     'center': middle, 'first_overflow': overflow,
                                     'second_normalized_sum': z})
    assert row == {'base': base, 'complete_radial_widths': [0, 1, 2],
                   'additional_sampled_widths': [3, 4, 8, 17], 'endpoint_splits': 2,
                   'branch_counts': counts, 'examples': examples}
    return sum(counts.values())


def validate_tail(row):
    base = row['base']
    assert tuple(row['head']) == HEADS[base]
    states = run_image(base, {None}, HEADS[base])
    seen, expected = {}, []
    while states not in seen:
        seen[states] = len(expected)
        expected.append({'tail_pairs': len(expected), 'states': sorted(states),
                         'empty_residual_accepted': any(accepted_center(base, s, None) for s in states),
                         'single_digit_residuals': [d for d in range(base) if any(accepted_center(base, s, d) for s in states)]})
        states = run_image(base, states, (base-1,))
    assert row['layers'] == normalized(expected)
    assert row['cycle_start'] == seen[states] == (4 if base == 6 else 0)
    assert row['cycle_length'] == len(expected)-seen[states] == 1
    assert states == frozenset((1, 0, a, c, 0) for a, c in product((0, 1), repeat=2))
    accepted = [d for d in range(base) if any(accepted_center(base, st, None)
                for st in run_image(base, states, (base-1+d,)))]
    assert row['two_digit_center_low_digits_at_stability'] == accepted == list(range(1, base, 2))
    assert all(not r['empty_residual_accepted'] and not r['single_digit_residuals'] for r in expected)
    assert row['literal_tail_high_digit'] == row['residual_high_digit'] == base-1
    assert row['literal_tail_low_digit'] == 0 and row['residual_minimum_width'] == 2


def validate_product(row):
    base = row['base']
    assert tuple(row['head']) == HEADS[base]
    states = {((0, 0, 1, carry, carry), None, False) for carry in (0, 1)}
    expected = []
    for required in HEADS[base]:
        states = {(target, image_target, wrong or source != required)
                  for state, image_state, wrong in states
                  for source, target in inverse_forward(base, state, required)
                  for image_target in inverse_image(base, image_state, source)}
        expected.append({'depth': len(expected)+1, 'states': sorted(states),
                         'state_count': len(states), 'deviating_state_count': sum(wrong for _, _, wrong in states)})
    assert row['layers'] == normalized(expected)
    assert row['image_source_prefix_forced_equal_to_head'] == (not any(wrong for _, _, wrong in states)) == (base in (6, 140))
    assert row['unclosed_path_used_as_finite_witness'] is False
    return sum(r['state_count'] for r in expected)


def verify_payload(data):
    assert data['schema'] == 'critical-head-defects-v1'
    assert data['backward_persistence_bases'] == [6, 140]
    for key in ('all_width_three_branch_identity', 'unchanged_output_head_iff_critical_domain'):
        assert data[key] is True
    for key in ('outer_source_domain_equivalence', 'base122_backward_persistence',
                'ordinary_lychrel_existence_asserted', 'infinite_finite_Q_seed_asserted'):
        assert data[key] is False
    for key in ('complete_head_branches', 'literal_controls', 'image_tail_languages', 'image_predecessor_products'):
        assert [row['base'] for row in data[key]] == list(HEADS)
    for row in data['complete_head_branches']:
        validate_constants(row)
    controls = sum(validate_controls(row, constants) for row, constants in zip(data['literal_controls'], data['complete_head_branches']))
    for row in data['image_tail_languages']:
        validate_tail(row)
    states = sum(validate_product(row) for row in data['image_predecessor_products'])
    witness = data['base122_entry_witness']
    assert witness['base'] == 122 and tuple(witness['head']) == HEADS[122]
    assert literal_q(*witness['initial'], 122) == tuple(witness['first'])
    assert literal_q(*witness['first'], 122) == tuple(witness['second'])
    assert list(radial(*witness['first'], 17, 122)) == witness['first_prefix'] != witness['head']
    assert radial(*witness['second'], 17, 122) == HEADS[122]
    assert witness['second_residual'] == [witness['second'][0]//122**17 % 122**3, 3]
    assert witness['backward_head_persistence_refuted'] is True
    assert witness['exit_then_reentry_asserted'] is witness['infinite_orbit_asserted'] is False
    return {'literal_controls': controls, 'product_layer_states': states,
            'complete_products_rebuilt': 3, 'exact_tail_languages_rebuilt': 3,
            'literal_counterexample_maps_replayed': 2}


def main():
    path = ROOT/'results/critical_head_defects_certificate.json.gz'
    data = json.loads(gzip.decompress(path.read_bytes()))
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == data['preserved_non_overview_bindings'] == 1212
    required = {'docs/critical-head-defects.md', 'lychrelf/critical_head_defects.py',
                'scripts/certify_critical_head_defects.py', 'scripts/validate_critical_head_defects.py',
                'tests/test_critical_head_defects.py'}
    assert set(data['source_hashes']) == required
    for name, digest in data['source_hashes'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest
    report = verify_payload(data)
    report.update(status='validated', certificate=str(path.relative_to(ROOT)),
                  certificate_sha256=sha256(path.read_bytes()).hexdigest(),
                  checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                  preserved_non_overview_bindings=1212,
                  validator_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                  independent_local_method='All sixteen inward carry quadruples; solve original pair sum, then check literal digit ranges.',
                  producer_arithmetic_or_transducer_imported=False,
                  all_width_block_proof_remains_written_obligation=True,
                  finite_census_used_as_infinite_orbit_proof=False)
    (ROOT/'results/critical_head_defects_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
