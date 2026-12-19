"""Independently check the finite arithmetic controls for the written theorem."""
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import root_cycle
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/spatial_reset_checkpoint_verification.json'
CHECKPOINT_SHA = 'eab7582a57cd3d67a8d9478443d307d19bf8fb244c279df3481cc3f0eaa849ac'
CERTIFICATE = 'results/odd_prime_power_families_certificate.json'
BOUND_FILES = {
    'lychrelf/odd_prime_power_families.py',
    'scripts/certify_odd_prime_power_families.py',
    'scripts/validate_odd_prime_power_families.py',
    'tests/test_odd_prime_power_families.py',
    'docs/odd-prime-power-families.md',
    'docs/auxiliary-stationary-rays.md',
    'docs/odd-interval-pulses.md',
    'docs/odd-interval-centers.md',
    'docs/odd-two-critical-reset.md',
    'results/odd_interval_centers_certificate.json.gz',
    'results/odd_interval_centers_validation.json',
}


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def scope(data):
    assert data['schema'] == 'odd-prime-power-families-v1'
    assert data['family'] == 'N=1781^k, b=(N-7)/2, integer k>=1'
    assert data['root_length_formula'] == '204*1781^(k-1)'
    for key in ('exactly_two_critical_sites',
                'every_positive_valuation_has_infinitely_many_bases',
                'actual_two_map_realization_imported'):
        assert data[key] is True, key
    for key in ('uniform_third_row_reset_asserted',
                'uniform_first_entry_upper_bound_asserted',
                'infinite_finite_center_orbit_asserted',
                'ordinary_lychrel_existence_asserted',
                'large_root_words_materialized'):
        assert data[key] is False, key


def exact_order(g, modulus, order, prime_factors):
    assert pow(g, order, modulus) == 1
    remaining = order
    for p in prime_factors:
        if remaining % p:
            continue
        assert pow(g, order//p, modulus) != 1
        while remaining % p == 0:
            remaining //= p
    assert remaining == 1, 'factor list must be complete'


def check_local(saved, prime, initial_order, initial_log, k):
    assert saved['prime'] == prime and saved['power'] == k
    e, modulus, order = initial_log, prime, initial_order
    assert pow(-2, e, modulus)*5 % modulus == 3
    assert len(saved['steps']) == k-1
    for h, step in enumerate(saved['steps'], 1):
        # Enumerate all possible lifts instead of solving the producer's equation.
        next_modulus = modulus*prime
        candidates = [j for j in range(prime)
                      if 5*pow(-2, e+j*order, next_modulus) % next_modulus == 3]
        assert len(candidates) == 1
        digit = candidates[0]
        assert step == {'level': h,
                        'coefficient': (pow(-2, order, next_modulus)-1)//modulus,
                        'digit': digit}
        e += digit*order
        modulus, order = next_modulus, order*prime
    assert saved['exponent'] == e and saved['order'] == order
    exact_order(-2, modulus, order, (2, 3, 13, 17, 137))
    assert 0 <= e < order and (5*pow(-2, e, modulus)) % modulus == 3
    return e, order


def check_member(row, k):
    assert row['k'] == k
    modulus, length = 1781**k, 204*1781**(k-1)
    base = (modulus-7)//2
    assert row['modulus'] == modulus and row['base'] == base
    assert row['root_length'] == length
    assert len(row['local_logs']) == 2
    local = [check_local(saved, p, t, e, k)
             for saved, (p, t, e) in zip(row['local_logs'], ((13, 12, 1), (137, 68, 13)))]
    assert gcd(local[0][1], local[1][1]) == 4
    exact_order(-2, modulus, length, (2, 3, 13, 17, 137))
    e = row['ratio_log']
    assert 0 <= e < length
    assert all(e % order == exponent for exponent, order in local)
    assert 5*pow(-2, e, modulus) % modulus == 3
    root = (modulus+5)//2
    assert gcd(root, modulus) == 1
    a_phase, d_phase = row['critical_A_phase'], row['critical_D_phase']
    assert a_phase == (e-1) % length
    assert d_phase == (a_phase+length//2) % length
    assert 4*root*pow(-2, a_phase, modulus) % modulus == modulus-3
    assert 4*root*pow(-2, d_phase, modulus) % modulus == 3
    assert pow(-2, length//2, modulus) == modulus-1
    assert (a_phase % 4, d_phase % 4, length % 8) == (0, 2, 4)
    nu, residual = 0, base+5
    while residual % 2 == 0:
        nu, residual = nu+1, residual//2
    assert row['valuation'] == nu
    assert row['intermediate_count'] == (nu+1)**2
    m = (base-1)//2
    count = sum(m*(left+right) % 2 == 0 for left in range(nu+1) for right in range(nu+1))
    assert row['minimum_width_2L_count'] == count
    assert row['minimum_width_2L_plus_1_count'] == (nu+1)**2-count


def check_valuation(row, nu):
    assert row['valuation'] == nu and row['positive_exponents_only'] is True
    modulus = 2**(nu+2)
    a, period = row['exponent_residue'], row['exponent_modulus']
    assert period == 2**nu and 0 <= a < period
    assert (pow(1781, a, modulus)+3) % modulus == 2**(nu+1)
    assert row['power_residue_mod_2_to_nu_plus_2'] == pow(1781, a, modulus)
    assert (pow(1781, (a+period//2) % period, modulus)+3) % modulus == 0
    exact_order(1781, modulus, period, (2,))
    # Small classes are also checked by a full residue census.
    if nu <= 10:
        matches = [k for k in range(period)
                   if (pow(1781, k, modulus)+3) % modulus == 2**(nu+1)]
        assert matches == [a]


def verify(data, bindings=True):
    scope(data)
    if bindings:
        assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
        assert digest(CHECKPOINT) == CHECKPOINT_SHA
        assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3650
        assert data['preserved_non_overview_bindings'] == 3650
        assert set(data['source_hashes']) == BOUND_FILES
        for path, expected in data['source_hashes'].items():
            assert digest(path) == expected, path
    assert len(data['prime_data']) == 2
    for row, p, order, e in zip(data['prime_data'], (13, 137), (12, 68), (1, 13)):
        assert all(p % divisor for divisor in range(2, isqrt(p)+1))
        exact_order(-2, p, order, (2, 3, 17))
        lifted_power = pow(-2, order, p*p)
        assert lifted_power != 1 and (lifted_power-1) % p == 0
        assert row == {'prime': p, 'order_mod_prime': order,
                       'order_power_mod_prime_square': lifted_power,
                       'ratio_log_mod_prime': e}
        assert 5*pow(-2, e, p) % p == 3
    assert data['positivity_mod_137'] == {
        'two_power_68': pow(2, 68, 137), 'minus_one_power_68': pow(-1, 68, 137),
        'five_power_68': pow(5, 68, 137)} == {
        'two_power_68': 1, 'minus_one_power_68': 1, 'five_power_68': 136}
    ks = list(range(1, 17))+[25, 32, 64]
    valuations = list(range(1, 65))+[128, 256]
    assert len(data['members']) == len(ks)
    for row, k in zip(data['members'], ks):
        check_member(row, k)
    assert len(data['valuation_classes']) == len(valuations)
    for row, nu in zip(data['valuation_classes'], valuations):
        check_valuation(row, nu)
    walk = root_cycle(887)
    assert len(walk) == 204
    sites = [(j, row['state'][0]) for j, row in enumerate(walk) if row['second_sum'] == 886]
    assert sites == [(12, 0), (114, 1)]
    return {'status': 'passed', 'member_controls': len(ks), 'valuation_classes': len(valuations),
            'literal_root_controls': [{'base': 887, 'length': 204, 'A': 12, 'D': 114}],
            'independent_enumeration_of_prime_power_log_lifts': True,
            'imports_new_producer_arithmetic': False,
            'unbounded_family_proof': 'docs/odd-prime-power-families.md',
            'preserved_non_overview_bindings': 3650 if bindings else None}


def main():
    report = verify(json.loads((ROOT/CERTIFICATE).read_text()))
    report.update(certificate=CERTIFICATE, certificate_sha256=digest(CERTIFICATE),
                  source_hashes={name: digest(name) for name in sorted(BOUND_FILES)})
    (ROOT/'results/odd_prime_power_families_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
