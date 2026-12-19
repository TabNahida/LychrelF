"""Independently replay columns of dyadic third avoiding prefix chains."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import root_cycle
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_critical_odd_growth import literal_q

CHECKPOINT = 'results/spatial_checkpoint_verification.json'
CHECKPOINT_SHA = '7f795005548805b0668efddf4977f02bd1b93d4664380b85ca289382b26c67d1'
CERTIFICATE = 'results/odd_late_critical_certificate.json.gz'
REPORT = 'results/odd_late_critical_validation.json'
BOUND_FILES = {CHECKPOINT, 'lychrelf/odd_late_critical.py', 'docs/odd-late-critical.md',
    'scripts/certify_odd_late_critical.py', 'scripts/validate_odd_late_critical.py',
    'tests/test_odd_late_critical.py', 'lychrelf/auxiliary_stationary_rays.py',
    'docs/odd-interval-pulses.md', 'docs/auxiliary-stationary-rays.md',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py',
    'scripts/validate_critical_odd_growth.py'}


def norm(row):
    return row[4]+row[2]-row[3]


def columns(base, carries, inputs, outputs):
    """Use actual sum columns, not the producer's normalized inverse formula."""
    assert len(carries) == len(inputs)+1 and len(inputs) == len(outputs)
    for row in carries:
        assert len(row) == 5 and all(type(x) is int for x in row)
        assert all(x in (0, 1) for x in row[:4]) and 0 <= row[4] < base
    for old, new, x, y in zip(carries, carries[1:], inputs, outputs):
        assert type(x) is int and type(y) is int and 0 <= x <= 2*base-2
        a, d, e, f, pending = old
        A, D, E, F, following = new
        high_first, u = divmod(x+a, base)
        low_first = x+D-base*d
        assert high_first == A and 0 <= low_first < base
        low_carry, low = divmod(u+low_first+e, base)
        high = u+low_first+F-base*f
        assert low_carry == E and 0 <= high < base and high == following
        assert low+pending == y


def verify_local(row):
    k, base = row['exponent'], row['base']
    assert type(k) is int and k >= 3 and base == 3*2**k-1
    assert row['phases'] == list(range(-2, k+3)) and row['terminal_phase'] == k+2
    assert row['critical_class'] == ('D' if k % 2 else 'A')
    m = base//2
    refs, lower, outer = (row[key] for key in ('reference_carries', 'lower_carries', 'outer_carries'))
    expected_first = [(1, 1), (1, 0), (0, 0), (0, 0)]
    expected_first += [(int(j % 2 != 0), int(j % 2 == 0)) for j in range(2, k+2)]
    expected_first += [(k % 2, k % 2)]
    expected_first = [(c ^ (k % 2), d ^ (k % 2)) for c, d in expected_first]
    assert [tuple(s[:2]) for s in refs] == expected_first
    for state in refs:
        assert state[2:4] == [1-state[0], 1-state[1]]
    stationary = [norm(a)+norm(b) for a, b in zip(refs, refs[1:])]
    columns(base, refs, stationary, stationary)
    assert refs[-1] == [0, 0, 1, 1, 1]
    sign = 1 if k % 2 else -1
    expected_pulse = [s+sign*m*int(j in (-1, 0))
                      for j, s in zip(row['phases'], stationary)]
    assert row['intermediate_word'] == expected_pulse
    assert [norm(s)-norm(r) for s, r in zip(lower, refs)] == [0, 0, sign*m]+[0]*(k+2)
    columns(base, lower, row['second_word'], row['intermediate_word'])
    columns(base, outer, row['third_word'], row['second_word'])
    assert all(0 < norm(state) < 2*m for state in outer)
    assert outer[0] == refs[0]
    assert row['second_word'][0]-stationary[0] == -sign*m
    assert row['third_word'][0]-stationary[0] == -sign*(m-1)//2
    # Normalize the complementary case before checking the closed formula.
    actual = [2*m-norm(s) if k % 2 else norm(s) for s in outer]
    assert actual[:4] == [(7*m+3)//4, (3*m-1)//2, (m+1)//2, (3*m-1)//2]
    for j in range(2, k+1):
        assert 2*actual[j+2] == m+(-1)**j*(2*j+1-3*2**(j-1))
        assert k <= actual[j+2] <= m-k
    assert m > 2*k+3
    assert actual[-2:] == ([(m+1)//2+k, (m-3)//2-k] if k % 2
                           else [(m-1)//2-k, (m+1)//2+k])
    return len(stationary)*2


def verify_complete(row):
    k, base, length = row['exponent'], row['base'], row['pair_count']
    assert base == 3*2**k-1
    walk = root_cycle(base)
    assert len(walk) == length and row['critical_phase'] == length-k-2
    assert row['suffix_start'] == length-k-4 >= 1
    stationary = [edge['input_symbol'] for edge in walk]
    assert row['stationary_word'] == stationary
    refs = [edge['state'] for edge in walk]+[walk[-1]['target_state']]
    i, m, sign = row['critical_phase'], base//2, 1 if k % 2 else -1
    assert refs[i][:2] == ((1, 1) if k % 2 else (0, 0)) and norm(refs[i]) == m
    assert row['intermediate_word'] == [s+sign*m*int(j in (i-1, i)) for j, s in enumerate(stationary)]
    for name, source_name, target_name in (
            ('first_carries', 'intermediate_word', 'stationary_word'),
            ('lower_carries', 'second_word', 'intermediate_word'),
            ('outer_carries', 'third_word', 'second_word')):
        assert row[name][0] in ([0, 0, 1, 0, 0], [0, 0, 1, 1, 1])
        columns(base, row[name], row[source_name], row[target_name])
        assert row[source_name] != stationary
    assert row['all_three_source_words_nonstationary'] is True
    return 3*length


def verify_family(row):
    assert row['exponent_family'] == 'k=360*r+9, r>=0'
    assert row['base_family'] == 'b=3*2**(360*r+9)-1'
    assert row['moduli'] == [17, 181]
    residues, x = set(), 1
    while x not in residues:
        residues.add(x)
        x = x*2 % 17
    residues |= {-x % 17 for x in residues}
    assert row['signed_powers_two_modulo_17'] == sorted(residues) and 5 not in residues
    for modulus in row['moduli']:
        orbit, x = [], 1
        while x not in orbit:
            orbit.append(x)
            x = -2*x % modulus
        assert x == 1 and row['orders_negative_two'][str(modulus)] == len(orbit)
        powers = [j for j, residue in enumerate(orbit) if residue == modulus-1]
        assert row['negative_one_exponents'][str(modulus)] == powers
        assert (3*pow(2, 10, modulus)+5) % modulus == 0
        assert pow(2, 360, modulus) == 1
    assert row['negative_one_exponents'] == {'17': [4], '181': [90]}
    assert row['critical_site_count'] == 1 and row['valuation_b_plus_5'] == 2
    assert row['third_avoiding_prefix_language_nonempty'] is True
    assert row['actual_finite_first_entry_at_time_three'] is True


def verify_center(row):
    """Replay entire middle suffixes, including the new pair from row two."""
    k, base = row['exponent'], row['base']
    assert type(k) is int and k >= 4 and base == 3*2**k-1
    m = base//2
    expected_stack = ([[0, 1, 1, 1, (3*m+3)//2+k], [1, 0, 1, 1, 1], [0, 0, 1, 1, 1]]
                      if k % 2 else
                      [[0, 0, 0, 0, (m+1)//2+k], [0, 1, 1, 0, 0], [0, 0, 1, 1, 1]])
    assert row['terminal_stack'] == expected_stack
    assert row['source_center_width'] == 2 and row['target_center_width'] == 5
    assert row['three_compatible_finite_maps'] is True
    assert row['sufficient_half_base_lower_bound'] == 2*k+(10 if k % 2 else 2)
    assert m >= row['sufficient_half_base_lower_bound']
    layers, carries = row['center_layers'], row['center_carries']
    assert len(layers) == 4 and len(carries) == 3
    assert layers[0] == {'pairs': [3*m+1 if k % 2 else m], 'middle': None}
    assert layers[-1] == {'pairs': [4*k+15, 8*k+34] if k % 2 else [4*k+4, 8*k+2],
                          'middle': 4*k+20 if k % 2 else 4*k-1}
    for j, layer in enumerate(layers):
        assert 2*len(layer['pairs'])+int(layer['middle'] is not None) == j+2
        assert all(type(x) is int and 0 <= x <= 2*base-2 for x in layer['pairs'])
        assert layer['middle'] is None or type(layer['middle']) is int and 0 <= layer['middle'] < base
    for j, path in enumerate(carries):
        source, target = layers[j], layers[j+1]
        assert path[0] == expected_stack[j]
        columns(base, path, source['pairs'], target['pairs'][:len(source['pairs'])])
        a, d, e, f, pending = path[-1]
        if source['middle'] is None:
            assert a == d and e == f
            assert target['middle'] == pending and len(target['pairs']) == len(source['pairs'])
        else:
            D, first_digit = divmod(2*source['middle']+a, base)
            F, last_digit = divmod(2*first_digit+e, base)
            assert D == d and F == f
            assert target['middle'] is None
            assert target['pairs'][-1] == pending+last_digit
            assert len(target['pairs']) == len(source['pairs'])+1
    return sum(len(path)-1 for path in carries)


def verify_literal_finite(row, chain, center):
    k, base, length = row['exponent'], row['base'], row['pair_count']
    assert k == chain['exponent'] == center['exponent']
    assert base == chain['base'] == center['base'] and length == chain['pair_count']
    assert row['source_width'] == 2*length+2 and row['first_entry_time'] == 3
    pairs = chain['third_word']+center['center_layers'][0]['pairs']
    low = [min(x, base-1) for x in pairs]
    digits = low+[x-y for x, y in zip(pairs, low)][::-1]
    states, flags = row['digit_states'], []
    assert len(states) == 4
    prefix_names = ['third_word', 'second_word', 'intermediate_word', 'stationary_word']
    for j in range(4):
        assert states[j] == digits and len(digits) == 2*length+2+j
        assert all(type(x) is int and 0 <= x < base for x in digits)
        prefix = [digits[i]+digits[-i-1] for i in range(length)]
        assert prefix == chain[prefix_names[j]]
        flags.append(prefix == chain['stationary_word'])
        central = center['center_layers'][j]
        tail = [digits[i]+digits[-i-1] for i in range(length, len(digits)//2)]
        assert tail == central['pairs']
        assert (digits[len(digits)//2] if len(digits) % 2 else None) == central['middle']
        if j != 3:
            digits = literal_q(digits, base)
            assert digits is not None
    assert row['S_prefix_flags'] == flags == [False, False, False, True]


def verify_data(data):
    assert data['schema'] == 'odd-late-critical-v1'
    assert data['uniform_construction_scope'] == 'all k>=3 for which b=3*2**k-1 is stationary-positive'
    for flag in ('finite_sampling_used_as_uniform_proof', 'minimum_realizing_width_asserted',
                 'uniform_maximum_entry_delay_asserted', 'ordinary_lychrel_existence_asserted'):
        assert data[flag] is False
    assert data['finite_center_closure_asserted'] is True
    assert data['finite_center_scope'] == 'all k>=4 for which b=3*2**k-1 is stationary-positive'
    assert data['finite_first_entry_time'] == 3 and data['finite_source_width'] == '2*L+2'
    verify_family(data['family'])
    assert [row['exponent'] for row in data['local_controls']] == list(range(3, 129))
    assert [row['exponent'] for row in data['complete_controls']] == [8, 9, 10, 14]
    local_columns = sum(verify_local(row) for row in data['local_controls'])
    full_columns = sum(verify_complete(row) for row in data['complete_controls'])
    assert [row['exponent'] for row in data['finite_center_controls']] == list(range(4, 130))
    center_columns = sum(verify_center(row) for row in data['finite_center_controls'])
    centers = {row['exponent']: row for row in data['finite_center_controls']}
    complete = {row['exponent']: row for row in data['complete_controls']}
    for row in data['local_controls']:
        if row['exponent'] >= 4:
            assert centers[row['exponent']]['terminal_stack'][:2] == [row['outer_carries'][-1], row['lower_carries'][-1]]
    for k, chain in complete.items():
        assert centers[k]['terminal_stack'] == [chain['outer_carries'][-1], chain['lower_carries'][-1], chain['first_carries'][-1]]
    assert [row['exponent'] for row in data['literal_finite_controls']] == [8, 9, 10]
    for row in data['literal_finite_controls']:
        k = row['exponent']
        verify_literal_finite(row, complete[k], centers[k])
    return {'local_exponents': len(data['local_controls']), 'complete_bases': len(data['complete_controls']),
            'local_raw_columns': local_columns, 'complete_raw_columns': full_columns,
            'finite_center_exponents': len(centers), 'finite_center_raw_columns': center_columns,
            'literal_finite_bases': len(data['literal_finite_controls']),
            'literal_finite_maps': 3*len(data['literal_finite_controls'])}


def main():
    raw = (ROOT/CERTIFICATE).read_bytes()
    data = json.loads(gzip.decompress(raw))
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == data['preserved_non_overview_bindings'] == 3408
    assert set(data['source_hashes']) == BOUND_FILES
    for name, expected in data['source_hashes'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    metrics = verify_data(data)
    report = {'status': 'odd_late_critical_independently_verified', **metrics,
              'certificate': CERTIFICATE,
              'certificate_sha256': sha256(raw).hexdigest(),
              'preserved_non_overview_bindings': 3408, 'checked_source_bindings': len(BOUND_FILES),
              'finite_center_closure_asserted': True,
              'finite_first_entry_time': 3, 'finite_source_width': '2*L+2',
              'minimum_realizing_width_asserted': False,
              'uniform_maximum_entry_delay_asserted': False,
              'ordinary_lychrel_existence_asserted': False}
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__': main()
