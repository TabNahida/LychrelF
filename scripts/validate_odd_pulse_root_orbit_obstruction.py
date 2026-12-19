"""Check an elementary obstruction to dropping actual Q-root membership.

No large multiplicative orbit is enumerated. Exact orders, parity characters,
and an independent raw tail replay establish the stated finite example.
"""
from hashlib import sha256
from math import gcd, lcm, prod
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.explore_odd_pulse_threshold_family import endpoint_control

FROZEN_CONTROL = 'results/odd_pulse_threshold_family_exploration.json'
FROZEN_SHA = 'e0e20687e5c7bbef10078f3fe5916dcd19097435a9952f0028dc193643ea1b9d'
REPORT = 'results/odd_pulse_root_orbit_obstruction.json'


def prime_by_trial_division(value):
    return value >= 2 and all(value % divisor for divisor in range(2, int(value**0.5)+1))


def order_certificate(modulus, order, factors):
    assert prod(factors) == order
    assert all(prime_by_trial_division(q) for q in factors)
    assert gcd(-2, modulus) == 1 and pow(-2, order, modulus) == 1
    quotients = {str(q): pow(-2, order//q, modulus) for q in sorted(set(factors))}
    assert all(value != 1 for value in quotients.values())
    return {'modulus': modulus, 'order': order, 'prime_factors_with_multiplicity': factors,
            'proper_prime_quotient_powers': quotients}


def main():
    p, q, half_order_q = 821, 1004425969, 17936178
    modulus = p*q
    base, m = (modulus-7)//2, (modulus-9)//4
    assert (modulus, base, m) == (824633720549, 412316860271, 206158430135)
    assert gcd(p, q) == gcd(modulus, 15) == 1
    assert m % 4 == 3 and (base+5) % 8 == 4
    orders = [order_certificate(p, 820, [2, 2, 5, 41]),
              order_certificate(q, 2*half_order_q, [2, 2, 3, 13, 227, 1013])]
    length = lcm(*(record['order'] for record in orders))
    assert length == 7353832980
    assert pow(-2, length//2, modulus) == modulus-1
    assert length//2 % 4 == 2
    characters = {'modulo_p': {'exponent': 410, 'generator_power': pow(-2, 410, p),
                               'three_power': pow(3, 410, p)},
                  'modulo_q': {'exponent': half_order_q,
                               'generator_power': pow(-2, half_order_q, q),
                               'three_power': pow(3, half_order_q, q)}}
    assert characters['modulo_p']['generator_power'] == characters['modulo_p']['three_power'] == p-1
    assert characters['modulo_q']['generator_power'] == q-1
    assert characters['modulo_q']['three_power'] == 1
    five = pow(5, 2*half_order_q, q)
    ratio = pow(3*pow(5, -1, q), 2*half_order_q, q)
    assert five == 755912353 != 1 and ratio == 298133124 != 1
    frozen_bytes = (ROOT/FROZEN_CONTROL).read_bytes()
    assert sha256(frozen_bytes).hexdigest() == FROZEN_SHA
    old = next(record for record in json.loads(frozen_bytes)['records'] if record['exponent'] == 19)
    fresh = endpoint_control(19)
    assert fresh == old['raw_endpoint_control']
    assert fresh['first_boundary_phase'] == 37 < length//2-2
    assert fresh['endpoint'] == base
    files = ('scripts/validate_odd_pulse_root_orbit_obstruction.py',
             'docs/odd-pulse-root-orbit-obstruction.md',
             'scripts/explore_odd_pulse_threshold_family.py', FROZEN_CONTROL,
             'scripts/validate_odd_single_critical_depth.py',
             'docs/odd-pulse-scalar-transient-review.md',
             'docs/odd-pulse-logarithmic-transient.md',
             'docs/stationary-arithmetic-classification.md')
    result = {'status': 'exact_root_membership_obstruction_verified',
              'base': base, 'half_base': m, 'modulus': modulus,
              'coprime_moduli': [p, q], 'order_certificates': orders,
              'stationary_cycle_length': length, 'opposite_critical_phase': length//2,
              'three_exclusion_parity_characters': characters,
              'five_exclusion_power_mod_q': five,
              'three_over_five_exclusion_power_mod_q': ratio,
              'actual_Q_root_stationary_positive': True,
              'actual_Q_root_critical_count': 0,
              'separate_legal_stationary_cycle_critical_count': 2,
              'complete_stationary_cycle_enumerated': False,
              'raw_endpoint_control': fresh,
              'target_positive_two_critical_root_conjecture_refuted': False,
              'uniform_endpoint_exclusion_asserted': False,
              'ordinary_lychrel_existence_asserted': False,
              'source_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in files}}
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'base': base,
                      'cycle_length': length, 'endpoint_phase': 37,
                      'actual_root_critical_count': 0}))


if __name__ == '__main__':
    main()
