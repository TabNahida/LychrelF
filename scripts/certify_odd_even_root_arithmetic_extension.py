"""Certify arithmetic premises for larger unbounded even-root families.

The all-exponent proofs are in the accompanying document. These fixed
controls use modular arithmetic only; they do not replay pulse tails.
"""
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import argparse
import json


ROOT = Path(__file__).resolve().parents[1]
BASELINE = 'results/root_window_checkpoint_verification.json'
BASELINE_SHA = '9c498b82c2fe2c9840716b75820343c7bc33fe669e498ea101708c5fdbd1d80e'
SEEDS = {
    13: (12, 1, 3, (2, 3), (12, 3)),
    29: (28, 25, 1, (2, 7), (28, 16)),
    137: (68, 13, 95, (2, 17), (136, 16)),
    12037: (708, 415, 8978, (2, 3, 59), (12036, 1293, 4096)),
}
PRODUCT_CONTROLS = ((1, 0, 1), (0, 1, 1), (1, 0, 3), (3, 0, 2),
                    (0, 3, 2), (1, 2, 2), (2, 3, 1), (9, 0, 5),
                    (0, 9, 5), (5, 2, 4), (65, 34, 16))
PRIME_CONTROLS = (1, 5, 9, 17, 33)


def memory_bound(phase):
    assert type(phase) is int and phase >= 2
    return 2*phase-3+4*((phase-2)//3)


def seed_certificates():
    records = []
    for p, (order, logarithm, coefficient, factors, powers) in SEEDS.items():
        assert all(p % d for d in range(2, isqrt(p)+1))
        remaining = order
        for q in factors:
            assert all(q % d for d in range(2, isqrt(q)+1))
            assert remaining % q == 0
            while remaining % q == 0:
                remaining //= q
        assert remaining == 1
        assert pow(-2, order, p) == 1
        assert tuple(pow(-2, order//q, p) for q in factors) == powers
        assert all(value != 1 for value in powers)
        assert pow(-2, order, p*p) == 1+coefficient*p
        assert coefficient % p != 0
        assert pow(-2, logarithm, p) == 3*pow(5, -1, p) % p
        assert logarithm % 2 == 1 and order % 8 == 4
        records.append({'prime': p, 'order': order, 'order_prime_factors': factors,
                        'proper_divisor_powers': powers, 'ratio_logarithm': logarithm,
                        'nonzero_lifting_coefficient': coefficient,
                        'five_to_order_mod_prime': pow(5, order, p)})
    assert pow(2, 68, 137) == 1 and pow(5, 68, 137) == 136
    assert pow(5, 708, 12037) == 1582
    return records


def lifted_log(p, exponent):
    """Exact principal-unit lifting; no modular orbit is enumerated."""
    assert type(exponent) is int and exponent >= 1
    order, logarithm, _, _, _ = SEEDS[p]
    modulus = p
    for _ in range(1, exponent):
        target = modulus*p
        coefficient = (pow(-2, order, target)-1)//modulus
        ratio = 3*pow(5, -1, target)*pow(-2, -logarithm, target) % target
        assert ratio % modulus == 1 and coefficient % p != 0
        digit = ((ratio-1)//modulus)*pow(coefficient, -1, p) % p
        logarithm += digit*order
        modulus, order = target, order*p
    assert pow(-2, logarithm, modulus) == 3*pow(5, -1, modulus) % modulus
    return modulus, order, logarithm


def combine_logs(locals_):
    """CRT after removing the shared factor four from the orders."""
    residue = locals_[0][2] % 4
    x, period = 0, 1
    for _, order, logarithm in locals_:
        assert logarithm % 4 == residue
        reduced = order//4
        assert gcd(period, reduced) == 1
        target = (logarithm-residue)//4 % reduced
        x += period*((target-x)*pow(period, -1, reduced) % reduced)
        period *= reduced
        x %= period
    return (residue+4*x) % (4*period)


def check_member(exponents, family):
    locals_ = [lifted_log(p, exponent) for p, exponent in exponents.items()]
    modulus = prod(row[0] for row in locals_)
    length = lcm(*(row[1] for row in locals_))
    logarithm = combine_logs(locals_) if len(locals_) > 1 else locals_[0][2]
    assert modulus % 16 == 5 and length % 8 == 4 and logarithm % 2 == 1
    assert pow(-2, logarithm, modulus) == 3*pow(5, -1, modulus) % modulus
    assert pow(-2, length, modulus) == 1
    factors = set()
    for p, exponent in exponents.items():
        factors.update(SEEDS[p][3])
        if exponent > 1:
            factors.add(p)
    assert all(pow(-2, length//q, modulus) != 1 for q in factors)
    assert pow(-2, length//2, modulus) == modulus-1
    half = (modulus-9)//4
    period = length//2
    critical_a = (logarithm-1) % length
    positive = (-critical_a) % length
    negative = (period-critical_a) % length
    phase, sign = (positive, 1) if positive < period else (negative, -1)
    assert 7 <= phase <= period-4 and phase % 2 == 0
    assert 3*pow(-2, phase, modulus) % modulus == (-10*sign) % modulus
    lower = half-4
    upper = memory_bound(period-4)
    margin = lower-upper
    assert margin > 0 and 20*length < 3*modulus
    assert 4*margin == modulus+51-4*length-16*(length//6)
    return {'family': family, 'exponents': {str(p): e for p, e in exponents.items()},
            'modulus_decimal': str(modulus), 'base_decimal': str((modulus-7)//2),
            'root_length_decimal': str(length), 'ratio_logarithm_decimal': str(logarithm),
            'signed_root_phase_decimal': str(phase), 'signed_root_sign': sign,
            'signed_root_phase_is_even': True, 'valuation_two_checked': True,
            'exact_order_checked_by_all_prime_divisors': True,
            'all_history_endpoint_bound_decimal': str(upper),
            'required_memory_lower_bound_decimal': str(lower),
            'strict_margin_decimal': str(margin),
            'formal_memory_at_astronomical_visit_computed': False,
            'raw_tail_replayed': False}


def check_product_orders():
    records = []
    for primes in ((13, 137), (29, 137), (13, 29, 137)):
        orders = [SEEDS[p][0] for p in primes]
        for i, p in enumerate(primes):
            for j, q in enumerate(primes):
                if i >= j:
                    continue
                assert gcd(orders[i], orders[j]) == 4
                assert orders[i] % q != 0 and orders[j] % p != 0
        n0, l0 = prod(primes), lcm(*orders)
        coefficient = 3*n0-20*l0
        assert coefficient > 0
        records.append({'active_primes': primes, 'modulus_seed': n0,
                        'order_seed': l0, 'order_ratio': f'{l0}/{n0}',
                        'positive_margin_numerator_coefficient': coefficient})
    assert [r['positive_margin_numerator_coefficient'] for r in records] == [1263, 2399, 126387]
    assert [pow(13, k, 16) for k in range(4)] == [1, 13, 9, 5]
    assert 29 % 16 == 13 and 137 % 16 == 9
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path,
                        default=ROOT/'results/odd_even_root_arithmetic_extension.json')
    args = parser.parse_args()
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    seeds = seed_certificates()
    products = check_product_orders()
    records = []
    for a, c, bexp in PRODUCT_CONTROLS:
        assert a >= 0 and c >= 0 and a+c >= 1 and bexp >= 1
        assert (a+c+2*bexp) % 4 == 3
        exponents = {p: e for p, e in ((13, a), (29, c), (137, bexp)) if e}
        records.append(check_member(exponents, 'independent_13_29_137_exponents'))
    for k in PRIME_CONTROLS:
        assert k % 4 == 1
        row = check_member({12037: k}, 'prime_power_12037')
        u = 12037**(k-1)
        assert int(row['strict_margin_decimal']) == (7317*u+51)//4
        assert int(row['all_history_endpoint_bound_decimal']) == 1180*u-19
        records.append(row)
    # Exact affine arithmetic: these inequalities hold for all U>=1.
    assert (Fraction(12037, 4)-1180, Fraction(-25, 4)+19) == (Fraction(7317, 4), Fraction(51, 4))
    assert Fraction(7317+51, 4) == 1842
    assert Fraction(421+51, 4) == 118
    result = {
        'schema': 'odd-even-root-arithmetic-extension-v1',
        'status': 'unbounded_arithmetic_extensions_certified',
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'prime_certificates': seeds, 'product_order_certificates': products,
        'family_statements': {
            'product': 'N=13^a*29^c*137^bexp; a,c>=0; a+c>=1; bexp>=1; a+c+2*bexp=3 modulo 4',
            'prime_power': 'N=12037^k; positive k=1 modulo 4',
            'base': '(N-7)/2', 'exact_order_criterion': 'N>4L+16*floor(L/6)-51',
            'sufficient_order_ratio': 'L/N<=3/20',
            'extinction_by_relative_phase': 'P-3=J-1',
        },
        'uniform_even_root_reduction': {
            'proved_order_bound': 'L/N<1/3',
            'proved_composite_order_bound': 'L/N<1/4 for at least two distinct prime factors',
            'sufficient_formal_memory_target': '|s_t^0|<m/9+2',
            'sufficient_composite_formal_memory_target': '|s_t^0|<m/3+5/2',
            'these_formal_memory_targets_proved_uniformly': False,
        },
        'arithmetic_controls': records,
        'summary': {'small_prime_certificates': len(seeds), 'product_order_cases': len(products),
                    'independent_product_controls': len(PRODUCT_CONTROLS),
                    'prime_power_controls': len(PRIME_CONTROLS),
                    'all_selected_controls_pass': True},
        'uniform_extinction_for_stated_families_proved': True,
        'third_normalized_reset_for_stated_families_proved': True,
        'fourth_avoiding_prefix_chain_excluded_for_stated_families': True,
        'arbitrary_prior_boundary_histories_allowed': True,
        'all_qualifying_even_root_bases_settled': False,
        'automatic_centered_criterion_counterexample_claimed': False,
        'all_exponent_result_is_finite_extrapolation': False,
        'large_root_words_enumerated': False, 'broad_base_scan_performed': False,
        'new_raw_tail_replay_performed': False, 'inherited_test_suites_rerun': False,
        'unrestricted_auxiliary_termination_proved': False,
        'ordinary_lychrel_existence_proved': False,
    }
    sources = ('scripts/certify_odd_even_root_arithmetic_extension.py',
               'docs/odd-even-root-arithmetic-extension.md',
               'docs/odd-pulse-centered-root-criterion.md',
               'docs/odd-pulse-unfinished-arithmetic-routes.md',
               'docs/odd-prime-power-families.md', 'docs/auxiliary-stationary-rays.md',
               'docs/odd-pulse-critical-root-cocycle.md', 'docs/odd-pulse-family-extinction.md',
               'docs/odd-pulse-memory.md', 'docs/odd-two-critical-reset.md')
    result['source_sha256'] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources}
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], **result['summary']}))


if __name__ == '__main__':
    main()
