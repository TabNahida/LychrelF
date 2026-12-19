"""Independent central equations and literal digit replay of interval centers.

No new producer arithmetic is imported. The frozen complete interval
certificate supplies coverage; every saved path and center is rechecked.
"""
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_critical_odd_growth import literal_q

CHECKPOINT = 'results/spatial_checkpoint_verification.json'
CHECKPOINT_SHA = '7f795005548805b0668efddf4977f02bd1b93d4664380b85ca289382b26c67d1'
CERTIFICATE = 'results/odd_interval_centers_certificate.json.gz'
PRIOR = 'results/odd_interval_pulses_certificate.json.gz'
PRIOR_REPORT = 'results/odd_interval_pulses_validation.json'
BOUND_FILES = {
    CHECKPOINT, PRIOR, PRIOR_REPORT,
    'docs/odd-interval-centers.md', 'lychrelf/odd_interval_centers.py',
    'scripts/certify_odd_interval_centers.py', 'scripts/validate_odd_interval_centers.py',
    'tests/test_odd_interval_centers.py', 'docs/odd-interval-pulses.md',
    'docs/odd-stationary-preimages.md', 'docs/odd-live-preimage-strips.md',
    'docs/odd-finite-entry.md', 'docs/auxiliary-stationary-rays.md',
    'scripts/validate_critical_odd_growth.py', 'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py',
}


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def read_prior():
    report = json.loads((ROOT/PRIOR_REPORT).read_text())
    assert report['status'] == 'odd_interval_pulses_independently_verified'
    assert report['certificate'] == PRIOR and report['certificate_sha256'] == digest(PRIOR)
    previous = json.loads(gzip.decompress((ROOT/PRIOR).read_bytes()))
    assert report['source_hashes'] == previous['source_hashes']
    for path, expected in previous['source_hashes'].items():
        assert digest(path) == expected, path
    assert len(previous['controls']) == 662
    assert sum(len(row['patterns']) for row in previous['controls']) == 955
    return previous


def column(base, source, symbol, target, output):
    a, d, e, f, p = source
    A, D, E, F, P = target
    assert all(type(x) is int and x in (0, 1) for x in (a, d, e, f, A, D, E, F))
    assert type(symbol) is int and 0 <= symbol <= 2*base-2
    u, v = symbol+a-base*A, symbol+D-base*d
    low, high = u+v+e-base*E, u+v+F-base*f
    assert all(0 <= x < base for x in (p, P, u, v, low, high))
    assert high == P and low+p == output


def reference(base, stationary):
    c, d, r = 0, 0, 1
    states = [(c, d, 1-c, 1-d, r-d+c)]
    for symbol in stationary:
        following = symbol-r
        C, D = d, (following-c) % 2
        target = (C, D, 1-C, 1-D, following-D+C)
        column(base, states[-1], symbol, target, symbol)
        states.append(target)
        c, d, r = C, D, following
    assert states[-1] == states[0] == (0, 0, 1, 1, 1)
    assert states[-2] == (1, 0, 0, 1, base//2)
    return states


def check_symbolic(data):
    assert data['parameter_scope'] == 'all integers m>=4, b=2m+1'
    assert data['finite_parameter_cutoff_used_as_proof'] is False
    assert len(data['odd_source_cases']) == 4
    for row, (a, d) in zip(data['odd_source_cases'], product((0, 1), repeat=2)):
        assert row['first_carries'] == [a, d]
        u = row['first_middle']
        assert u in (0, 1) and u == (a+d) % 2
        slope, constant = row['source_middle_coefficients']
        # 2z+a-(2m+1)d=u is an identity in unbounded m.
        assert 2*slope-2*d == 0 and 2*constant+a-d == u
        # Affine lower and upper digit bounds hold for every m>=4.
        for coef, shift in ((slope, constant), (2-slope, -constant)):
            assert coef >= 0 and 4*coef+shift >= 0
        assert 2*u <= 8 and row['new_pair'] == 2*u+1
    assert data['following_even_source_cases'] == [
        {'source_pair': 1, 'new_pair': 3, 'new_middle': 2},
        {'source_pair': 3, 'new_pair': 7, 'new_middle': 6}]
    for row in data['following_even_source_cases']:
        t = row['source_pair']
        assert 0 <= t <= 8 and 0 <= 2*t <= 8 and 0 <= 2*t+1 <= 8
    return 6


def check_trajectory(base, saved, pairs, middle, target, stationary):
    low, high = [], []
    for total in pairs:
        lo = total if total < base else base-1
        hi = total-lo
        assert 0 <= lo < base and 0 <= hi < base
        low.append(lo)
        high.insert(0, hi)
    digits = low+([] if middle is None else [middle])+high
    assert len(saved) == 3
    for time, row in enumerate(saved):
        assert row['width'] == len(digits)
        actual = [digits[i]+digits[-1-i] for i in range(len(digits)//2)]
        central = digits[len(digits)//2] if len(digits) % 2 else None
        assert row == {'width': len(digits), 'pairs': actual, 'middle': central}
        if time == 1:
            assert actual[:len(target)] == target and sum(digits) % 2 == 1
        if time == 2:
            assert actual[:len(stationary)] == stationary and sum(digits) % 2 == 1
        if time < 2:
            digits = literal_q(digits, base)
            assert digits is not None
    if target != stationary:
        assert all(row['pairs'][:len(stationary)] != stationary for row in saved[:2])


def verify_control(data, prior):
    base, length, m = prior['base'], prior['pair_count'], prior['base']//2
    stationary = prior['patterns'][0]['intermediate_word']
    assert data['base'] == base and data['pair_count'] == length
    assert data['valuation_b_plus_5'] == prior['valuation_b_plus_5']
    assert data['critical_sites'] == prior['critical_sites']
    assert data['stationary_word'] == stationary
    refs = reference(base, stationary)
    assert len(data['patterns']) == len(prior['patterns'])
    even, nonstationary = 0, 0
    for row, old in zip(data['patterns'], prior['patterns']):
        choices, target, pairs, carries = (row[name] for name in
            ('interval_lengths', 'intermediate_word', 'source_pairs', 'source_carries'))
        assert choices == old['interval_lengths'] and target == old['intermediate_word']
        assert pairs == old['predecessor_word'] and carries == old['predecessor_carries']
        assert len(carries) == length+1 and len(pairs) == len(target) == length
        assert carries[0] in ([0, 0, 1, 0, 0], [0, 0, 1, 1, 1])
        heights = [0]*(length+1)
        for (phase, sign), size in zip(prior['critical_sites'], choices):
            for distance in range(size):
                heights[phase-distance] = sign*(-1)**distance
        assert heights == old['heights'] and heights[0] == heights[-1] == heights[-2] == 0
        assert target == [stationary[i]+m*(heights[i]+heights[i+1]) for i in range(length)]
        assert sum(target) == sum(stationary)+2*m*sum(heights[1:length])
        assert sum(target) % 2 == sum(stationary) % 2 == 0
        for i, x in enumerate(pairs):
            column(base, carries[i], x, carries[i+1], target[i])
            assert carries[i+1][2] == carries[i][3]
            a, d, e, f, p = carries[i+1]
            c, dd, _, _, k = refs[i+1]
            assert p+e-f == k+dd-c+m*heights[i+1]
            assert (a+d-c-dd-m*sum(heights[1:i+2])) % 2 == 0
        a, d, e, f, p = carries[-1]
        assert (e, f, p) == (0, 0, 1)
        parity = m*sum(choices) % 2
        assert row['parity'] == parity == (a+d) % 2
        assert row['minimum_initial_width'] == 2*length+parity
        z = row['odd_source_middle']
        assert type(z) is int and 0 <= z < base
        u = 2*z+a-base*d
        assert u == parity and 2*u+e-base*f == 2*parity
        odd = row['odd_width_witness']
        check_trajectory(base, odd, pairs, z, target, stationary)
        t = 1+2*parity
        assert odd[1] == {'width': 2*length+2, 'pairs': target+[t], 'middle': None}
        assert odd[2] == {'width': 2*length+3, 'pairs': stationary+[2*t+1], 'middle': 2*t}
        if parity:
            assert row['even_width_witness'] is None and a != d
        else:
            even += 1
            assert a == d
            witness = row['even_width_witness']
            check_trajectory(base, witness, pairs, None, target, stationary)
            assert witness[1] == {'width': 2*length+1, 'pairs': target, 'middle': 1}
            assert witness[2] == {'width': 2*length+2, 'pairs': stationary+[5], 'middle': None}
        assert row['first_entry_time'] == (2 if target != stationary else 1)
        nonstationary += target != stationary
    assert data['even_width_patterns'] == even
    return len(data['patterns']), even, nonstationary


def verify_family(rows):
    assert [row['r'] for row in rows] == [0, 1, 2]
    assert {pow(2, t, 17) for t in range(8)} == {1, 2, 4, 8, 16, 15, 13, 9}
    assert [t for t in range(6) if pow(-2, t, 7) == 6] == [3]
    assert [t for t in range(8) if pow(-2, t, 17) == 16] == [4]
    for row in rows:
        r, nu = row['r'], row['nu']
        assert nu == 24*r+9
        b, N = row['base'], row['modulus']
        assert b == 5*2**nu-5 and N == 2*b+7 and N % 119 == 0
        w0, wA = b+6, 3*(b//2)+6
        assert (pow(-2, nu, N)*w0-wA) % N == 0
        assert row['interval_count'] == nu+1
        assert row['even_width_interval_count'] == (nu+1)//2 == 12*r+5


def verify(data, bindings=True, previous=None):
    assert data['schema'] == 'odd-interval-centers-v1'
    assert data['base_scope'] == 'all stationary-positive odd b>5'
    assert data['finite_interval_realizability_asserted'] is True
    assert data['minimum_width'] == '2L+(m*sum(interval_lengths) mod 2)'
    assert data['nonstationary_first_entry_time'] == 2
    assert data['short_boundary'] == 'finite Pre_(2L-1)(Pre(S)) is empty'
    for flag in ('uniform_temporal_entry_bound_asserted', 'arbitrary_Q_termination_asserted',
                 'infinite_finite_center_orbit_asserted', 'ordinary_lychrel_existence_asserted'):
        assert data[flag] is False
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == 3408
    if bindings:
        assert digest(CHECKPOINT) == CHECKPOINT_SHA
        assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3408
        assert set(data['source_hashes']) == BOUND_FILES
        for name, expected in data['source_hashes'].items():
            assert digest(name) == expected, name
    if previous is None:
        previous = read_prior()
    check_symbolic(data['symbolic_centers'])
    verify_family(data['unbounded_family_controls'])
    assert [row['base'] for row in data['controls']] == [row['base'] for row in previous['controls']]
    totals = [verify_control(row, old) for row, old in zip(data['controls'], previous['controls'])]
    return {'status': 'odd_interval_centers_independently_verified',
            'control_bases': len(totals), 'interval_patterns': sum(t[0] for t in totals),
            'odd_width_witnesses': sum(t[0] for t in totals),
            'even_width_witnesses': sum(t[1] for t in totals),
            'nonstationary_two_map_patterns': sum(t[2] for t in totals),
            'symbolic_center_cases': 6, 'preserved_non_overview_bindings': 3408,
            'imports_new_producer_arithmetic': False,
            'large_family_root_cycles_enumerated': False}


def main():
    report = verify(json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes())))
    report['certificate'] = CERTIFICATE
    report['certificate_sha256'] = digest(CERTIFICATE)
    report['source_hashes'] = {name: digest(name) for name in sorted(BOUND_FILES)}
    (ROOT/'results/odd_interval_centers_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({key: value for key, value in report.items() if key != 'source_hashes'}))


if __name__ == '__main__':
    main()
