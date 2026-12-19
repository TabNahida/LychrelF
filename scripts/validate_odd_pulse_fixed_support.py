"""Exact controls for fixed-support and weighted-power extinction criteria.

The unbounded proof is in the English note. These selected arithmetic
controls neither scan bases nor simulate raw pulse dynamics.
"""
from fractions import Fraction
from hashlib import sha256
from math import isqrt, lcm, prod
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/conductor_pulse_checkpoint_verification.json'
BASELINE_SHA = '69ebc8ef9fbbc81bdea6cc2e8d95a8b7d7d2835eb2a73ff9a286c8b88e5c3bc6'
NOTE = 'docs/odd-pulse-fixed-support-extinction.md'
SCRIPT = 'scripts/validate_odd_pulse_fixed_support.py'
REPORT = 'results/odd_pulse_fixed_support.json'
PRIMES = (
    (13, 12, 1, 3), (29, 28, 1, 1), (137, 68, 1, 95),
    (1093, 364, 2, 891), (3511, 3510, 2, 51),
    (6661, 2220, 1, 1751), (8389, 2796, 1, 7849),
    (9829, 1404, 1, 2043), (11701, 2340, 1, 7532),
    (20101, 6700, 1, 8393),
)


def prime_factors(n):
    factors = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            factors.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        factors.append(n)
    return factors


def prime_certificates():
    rows = []
    for p, d, w, coefficient in PRIMES:
        assert all(p % q for q in range(2, isqrt(p)+1))
        factors = prime_factors(d)
        assert (p-1) % d == 0 and pow(-2, d, p) == 1
        witnesses = {str(q): pow(-2, d//q, p) for q in factors}
        assert all(value != 1 for value in witnesses.values())
        assert pow(-2, d, p**w) == 1
        lift = pow(-2, d, p**(w+1))
        assert lift != 1 and (lift-1)//p**w == coefficient
        assert pow(2, p-1, p**w) == 1
        fermat_lift = pow(2, p-1, p**(w+1))
        assert fermat_lift != 1
        rows.append({'prime': p, 'order_mod_prime': d, 'lifting_depth': w,
                     'order_prime_factors': factors, 'proper_quotient_witnesses': witnesses,
                     'first_nonzero_lift_coefficient': coefficient,
                     'fermat_first_nonzero_lift_coefficient': (fermat_lift-1)//p**w})
    return rows


def order_control(exponents):
    data = {p: (d, w) for p, d, w, _ in PRIMES}
    modulus = prod(p**e for p, e in exponents.items())
    weight = prod(p**min(e, data[p][1]) for p, e in exponents.items())
    local_orders = []
    factors = set()
    for p, e in sorted(exponents.items()):
        d, w = data[p]
        local = d*p**max(e-w, 0)
        local_orders.append(local)
        factors.update(prime_factors(d))
        if e > w:
            factors.add(p)
    order = lcm(*local_orders)
    assert pow(-2, order, modulus) == 1
    quotient_witnesses = {str(q): pow(-2, order//q, modulus) for q in sorted(factors)}
    assert all(value != 1 for value in quotient_witnesses.values())
    assert modulus % weight == 0 and order % (modulus//weight) == 0
    fixed_support_constant = prod(p**data[p][1] for p in exponents)
    assert weight <= fixed_support_constant
    return {
        'exponents': {str(p): e for p, e in sorted(exponents.items())},
        'modulus': str(modulus), 'order': str(order),
        'truncated_weight': str(weight),
        'integer_order_divisor': str(modulus//weight),
        'quotient_witnesses': {q: str(v) for q, v in quotient_witnesses.items()},
        'fixed_support_constant': str(fixed_support_constant),
        'arithmetic_control_only': True,
    }


def selected_orders():
    prime_powers = []
    for p, _, w, _ in PRIMES:
        for e in sorted({1, w, w+1, 3*w, 5*w}):
            prime_powers.append(order_control({p: e}))
    mixtures = [order_control(e) for e in (
        {13: 1, 137: 1}, {13: 2, 137: 3}, {13: 1, 9829: 3},
        {1093: 2, 6661: 1}, {1093: 3, 6661: 5},
        {1093: 10, 3511: 6}, {8389: 1, 9829: 4},
        {11701: 3, 20101: 3},
    )]
    assert len(prime_powers) == 42 and len(mixtures) == 8
    return {'prime_power_controls': prime_powers, 'mixed_support_controls': mixtures}


def exact_constants():
    q44 = (1+44*Fraction(7, 10))/2**11
    assert q44 == Fraction(159, 10240)
    assert Fraction(1, 64)-q44 == Fraction(1, 10240) > 0
    assert -Fraction(1, 4)+Fraction(1, 23) < 0
    threshold_coefficient = Fraction(200, 3*64)
    assert threshold_coefficient == Fraction(25, 24)
    margin44 = (2-threshold_coefficient)*2**33-Fraction(50, 3)
    assert margin44 == 8232020634 > 0
    assert 16**5 == 2**20 < 2**44

    q72 = (1+72*Fraction(7, 10))/2**12
    assert q72 == Fraction(257, 20480)
    assert -Fraction(1, 6)+Fraction(1, 37) < 0
    cubic_coefficient = Fraction(200, 3)*q72
    assert cubic_coefficient == Fraction(1285, 1536) < 1
    cubic_margin = (1-cubic_coefficient)*2**48-Fraction(50, 3)
    assert cubic_margin > 0

    naive = order_control({1093: 2})
    assert int(naive['order']) == 364 < 1093
    return {
        'weighted_criterion': 'N>=2^44 and N>=16W(N)^4',
        'fixed_support_cutoff': 'max(2^44,16C_S^4)',
        'quarter_power_log_upper_at_2_to_44': str(q44),
        'quarter_power_margin_below_one_over_64': '1/10240',
        'weighted_length_margin_at_2_to_44': str(margin44),
        'fifth_weighted_exponent_cutoff': 44,
        'cubic_weighted_exponent_cutoff': 72,
        'sixth_power_log_upper_at_2_to_72': str(q72),
        'cubic_length_threshold_coefficient': str(cubic_coefficient),
        'cubic_length_margin_at_2_to_72': str(cubic_margin),
        'negative_radical_control': {
            'modulus': 1093**2, 'order': 364,
            'N_over_radical': 1093, 'naive_radical_lower_bound_valid': False,
            'qualifying_pulse_or_survival_counterexample_asserted': False,
        },
    }


def main():
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    assert preserve(json.loads((ROOT/BASELINE).read_text())) == 2140
    certificates = prime_certificates()
    orders = selected_orders()
    constants = exact_constants()
    sources = (
        BASELINE, NOTE, SCRIPT,
        'docs/odd-pulse-antipodal-cutoff.md',
        'docs/odd-pulse-antipodal-cutoff-review.md',
        'results/odd_pulse_antipodal_cutoff.json',
        'docs/odd-even-root-arithmetic-extension.md',
        'docs/odd-prime-power-families.md',
        'docs/odd-two-critical-reset.md',
    )
    report = {
        'status': 'fixed_support_and_weighted_power_extinction_controls_passed',
        'baseline_sha256': BASELINE_SHA,
        'summary': {'small_prime_certificates': len(certificates),
                    'delayed_lifting_primes': sum(row['lifting_depth'] > 1 for row in certificates),
                    'prime_power_order_controls': len(orders['prime_power_controls']),
                    'mixed_support_order_controls': len(orders['mixed_support_controls']),
                    'false_radical_bound_controls': 1},
        'prime_certificates': certificates, 'order_controls': orders,
        'exact_constants': constants,
        'unbounded_fixed_support_finiteness_proved_in_note': True,
        'unbounded_weighted_power_classes_proved_in_note': True,
        'all_earlier_boundary_histories_allowed': True,
        'third_reset_and_fourth_avoiding_exclusion_under_hypotheses': True,
        'all_powers_of_a_qualifying_seed_assumed_qualifying': False,
        'non_wieferich_assumption_used_in_general_order_bound': False,
        'remaining_fixed_support_moduli_exhaustively_checked': False,
        'all_odd_root_extinction_asserted': False,
        'finite_controls_used_as_unbounded_proof': False,
        'floating_point_arithmetic_used': False,
        'broad_base_scan_performed': False,
        'raw_pulse_replay_performed': False,
        'historical_test_suites_rerun': False,
        'ordinary_lychrel_existence_asserted': False,
        'source_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
    }
    assert preserve(json.loads((ROOT/BASELINE).read_text())) == 2140
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], **report['summary']}))


if __name__ == '__main__':
    main()
