"""Certify the exponent-77 exclusion using an odd-order small divisor.

No primality, exact multiplicative order, or factorization oracle is used.
The CRT residues support a written infinite congruence-class exclusion.
"""
from hashlib import sha256
from math import gcd
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
REPORT = 'results/odd_threshold_odd_order_obstruction.json'
ARCHIVE = 'results/odd_pulse_threshold_scout_archive/pulse_threshold_crt_scout.json'


def certificate():
    divisor, odd_exponent, exponent = 1619, 809, 77
    modulus = 3*4**exponent-16*exponent+21
    cofactor = 42314940858484295423593407370954766242354439
    assert modulus == divisor*cofactor
    assert gcd(modulus, 15) == 1 and gcd(divisor, odd_exponent) == 1
    assert divisor > 2 and odd_exponent % 2 == 1
    generator_power = pow(-2, odd_exponent, divisor)
    negative_power = pow(-1, odd_exponent, divisor)
    assert generator_power == 1 and negative_power != 1
    assert pow(4, odd_exponent, divisor) == 1
    period = divisor*odd_exponent
    residues = []
    for r in range(odd_exponent):
        a = (3*pow(4, r, divisor)+21)*pow(16, -1, divisor) % divisor
        n = r+odd_exponent*((a-r)*pow(odd_exponent, -1, divisor) % divisor)
        assert 0 <= n < period and n % odd_exponent == r and n % divisor == a
        # Check the original expression, not just the CRT construction.
        assert (3*pow(4, n, divisor)-16*n+21) % divisor == 0
        residues.append(n)
    residues.sort()
    assert len(residues) == len(set(residues)) == odd_exponent
    assert exponent in residues
    gcd_excluded, gcd_allowed = [], []
    for n in range(30):
        divisible_three = (3*pow(4, n, 3)-16*n+21) % 3 == 0
        divisible_five = (3*pow(4, n, 5)-16*n+21) % 5 == 0
        assert divisible_three == (n % 3 == 0)
        assert divisible_five == (n % 10 in (3, 4))
        (gcd_excluded if divisible_three or divisible_five else gcd_allowed).append(n)
    assert len(gcd_excluded) == 14 and len(gcd_allowed) == 16
    historical = [row for row in json.loads((ROOT/ARCHIVE).read_text())['records'] if row['n'] == exponent]
    assert len(historical) == 1
    old = historical[0]
    assert old['status'] == 'unresolved' and old['reason'] == 'factor primality unresolved'
    assert int(old['N']) == modulus and old['factors'] == [divisor, cofactor]
    return {
        'status': 'odd_order_divisor_exclusion_certified',
        'exponent': exponent, 'modulus_decimal': str(modulus),
        'divisor': divisor, 'cofactor_decimal': str(cofactor),
        'odd_annihilating_exponent': odd_exponent,
        'generator_power_mod_divisor': generator_power,
        'minus_one_power_mod_divisor': negative_power,
        'minus_one_in_global_generated_subgroup': False,
        'qualifying_two_critical_root_member': False,
        'large_factor_primality_used': False,
        'exact_generator_order_used': False,
        'historical_record': old,
        'historical_record_modified': False,
        'new_exclusion_reason': 'An odd annihilating exponent on a divisor excludes -1 globally.',
        'infinite_exponent_classes': {
            'period': period, 'residue_count': len(residues), 'residues': residues,
            'density_numerator': 1, 'density_denominator': divisor,
            'minimal_period_asserted': False,
            'example_progression': {'initial_exponent': exponent, 'step': period}},
        'gcd_exclusions_modulo_30': gcd_excluded,
        'gcd_allowed_classes_modulo_30': gcd_allowed,
        'all_threshold_exponents_excluded_asserted': False,
        'other_historical_cases_independently_replayed': False,
        'uniform_extinction_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
    }


def main():
    result = certificate()
    sources = ('scripts/certify_odd_threshold_odd_order_obstruction.py',
               'docs/odd-threshold-odd-order-obstruction.md', ARCHIVE,
               'docs/stationary-arithmetic-classification.md',
               'docs/odd-pulse-root-orbit-obstruction.md')
    result['source_sha256'] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources}
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'resolved_exponent': result['exponent'],
                      'qualifying_member': result['qualifying_two_critical_root_member'],
                      'infinite_class_count': result['infinite_exponent_classes']['residue_count']}))


if __name__ == '__main__':
    main()
