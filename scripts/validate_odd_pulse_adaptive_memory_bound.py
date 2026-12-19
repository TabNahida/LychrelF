"""Exact controls for unit-gap cancellation and odd-frequency pulse memory.

Only this continuation's arithmetic is evaluated. Frozen reports are read
and their source bindings checked; no historical validation entry point,
raw replay, or broad modulus scan is rerun.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial, gcd, isqrt
from pathlib import Path
import json

from validate_binary_guarded_returns import preserve

ROOT = Path(__file__).resolve().parents[1]
BASELINE = 'results/balanced_pulse_checkpoint_verification.json'
BASELINE_SHA = '4ebf9a1dc4286607ffb21bc8c1eacbcb0926771698e9bfb8684ac1d12c8f9b18'
REPORT = 'results/odd_pulse_adaptive_memory_bound.json'
N0 = 2**30


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def rational_certificates():
    pi_lower = 4*sum(Q((-1)**j, 2*j+1) for j in range(64))
    pi_upper = 4*sum(Q((-1)**j, 2*j+1) for j in range(7))
    assert pi_lower > Q(25, 8)
    assert pi_upper < Q(10, 3)
    assert Q(10, 3)**2 < 12
    exp_lower = sum(Q(347, 500)**j/factorial(j) for j in range(7))
    assert exp_lower > 2
    log2_lower = 2*(Q(1, 3)+Q(1, 3)**3/3)
    log3_lower = 2*(Q(1, 2)+Q(1, 2)**3/3)
    assert log2_lower == Q(56, 81)
    assert log3_lower == Q(13, 12)
    log12_lower = 2*log2_lower+log3_lower
    assert log12_lower == Q(799, 324) > Q(49, 20)
    exp3_lower = sum(Q(3)**j/factorial(j) for j in range(4))
    assert exp3_lower == 13 > 12
    assert Q(32)/Q(25, 8)**2 == Q(2048, 625)
    assert -Q(1, 2)+Q(1, 21)+Q(1, 19) < 0
    return {
        'pi_lower_alternating_terms': 64,
        'pi_lower_rational': str(pi_lower),
        'pi_upper_alternating_terms': 7,
        'pi_upper_rational': str(pi_upper),
        'pi_lower_simplification': '25/8',
        'pi_upper_simplification': '10/3',
        'exponential_lower_for_log2_terms': 7,
        'exponential_lower_at_347_over_500': str(exp_lower),
        'log2_lower': str(log2_lower), 'log2_upper': '347/500',
        'log3_lower': str(log3_lower), 'log12_lower': str(log12_lower),
        'log12_lower_simplification': '49/20', 'log12_upper': '3',
        'exp3_four_term_lower': str(exp3_lower),
        'memory_multiplier_upper': '2048/625',
        'monotonicity_log_derivative_upper': str(-Q(1, 2)+Q(1, 21)+Q(1, 19)),
    }


def unit_gap_controls():
    controls = []
    for modulus, k in ((13, 4), (169, 12), (481, 12),
                       (1417, 12), (58097, 36)):
        c = 4*(pow(2, k, modulus)-1) % modulus
        divisor = gcd(c, modulus)
        height = 14*k+10
        assert 0 < divisor < modulus
        right_sides = list(range(-height//divisor*divisor,
                                 height+1, divisor))
        right_sides = [a for a in right_sides if a and abs(a) <= height]
        assert len(right_sides) == 2*(height//divisor)
        residues = {a % modulus for a in right_sides}
        actual = []
        zero_unit_solutions = 0
        for w in range(1, modulus):
            if gcd(w, modulus) != 1:
                continue
            value = c*w % modulus
            zero_unit_solutions += value == 0
            if value in residues:
                actual.append(w)
        assert zero_unit_solutions == 0
        congruence_bound = len(right_sides)*divisor
        assert len(actual) <= congruence_bound <= 28*k+20
        if divisor > height:
            assert not actual and not right_sides
        controls.append({
            'N': modulus, 'k': k, 'coefficient_mod_N': c,
            'gcd': divisor, 'right_side_height': height,
            'admissible_nonzero_integer_right_sides': len(right_sides),
            'unrestricted_solution_sum_bound': congruence_bound,
            'unit_candidate_coordinates': len(actual),
            'zero_unit_solutions': zero_unit_solutions,
            'uniform_bound': 28*k+20,
            'candidate_coordinate_sha256': sha256(json.dumps(actual).encode()).hexdigest(),
        })
    modulus, k = 65537, 32
    assert all(modulus % p for p in range(2, isqrt(modulus)+1))
    assert pow(2, k, modulus) == 1
    assert gcd(4*(2**k-1), modulus) == modulus
    assert modulus-1 > 28*k+20
    nonunit_modulus, nonunit_k, nonunit_w = 169, 12, 13
    assert gcd(nonunit_w, nonunit_modulus) > 1
    assert 4*(2**nonunit_k-1)*nonunit_w % nonunit_modulus == 0
    return {
        'selected_controls': controls,
        'negative_controls': {
            'complete_order_return': {
                'N': modulus, 'k': k, 'gcd': modulus,
                'zero_right_side_unit_solutions': modulus-1,
                'inapplicable_uniform_bound': 28*k+20,
                'excluded_by_actual_gap_k_below_order': True,
            },
            'nonunit_zero_right_side': {
                'N': nonunit_modulus, 'k': nonunit_k, 'w': nonunit_w,
                'excluded_by_unit_reference_hypothesis': True,
            },
        },
    }


def prime_divisors(n):
    result, p = [], 2
    while p*p <= n:
        if n % p == 0:
            result.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        result.append(n)
    return result


def odd_frequency_controls():
    controls = []
    for modulus, period in ((13, 6), (37, 18), (169, 78), (6661, 1110)):
        assert gcd(modulus, 30) == 1
        assert pow(4, period, modulus) == 1
        factors = prime_divisors(period)
        assert all(pow(4, period//p, modulus) != 1 for p in factors)
        half = period//2
        assert period % 2 == 0 and pow(4, half, modulus) == modulus-1
        coordinates = [3*pow(4, j, modulus) % modulus for j in range(period)]
        parity = [2*(w % 2)-1 for w in coordinates]
        assert all(parity[j+half] == -parity[j] for j in range(half))
        assert sum(parity) == 0
        # F(X)=(1-X^half)*A(X), so evaluation at every even
        # period-th-root frequency vanishes without numerical DFT.
        polynomial = parity[:half]+[-a for a in parity[:half]]
        assert polynomial == parity
        odd_harmonic = sum(Q(1, j) for j in range(1, period, 2))
        reflected_harmonic = sum(Q(1, j)+Q(1, period-j)
                                  for j in range(1, period, 2))
        assert reflected_harmonic == 2*odd_harmonic
        controls.append({
            'N': modulus, 'P': period, 'prime_divisors_of_P': factors,
            'antipodal_half_period': half,
            'zero_even_frequencies_by_polynomial_factor': half,
            'odd_frequency_count': half,
            'odd_harmonic_sum': str(odd_harmonic),
            'parity_sequence_sha256': sha256(json.dumps(parity).encode()).hexdigest(),
            'full_pulse_qualification_asserted': False,
        })
    return controls


def exact_memory_constants():
    cutoff = N0
    k = 185
    terms = [{'k': j, 'unit_gap_coordinate_bound': 28*j+20}
             for j in range(2, k+1)]
    mass = sum(row['unit_gap_coordinate_bound'] for row in terms)
    assert mass == 14*k*k+34*k-48 == 485392
    for check_k in (1, 2, 3, 12, 51, 185, 1000):
        assert sum(28*j+20 for j in range(2, check_k+1)) == 14*check_k**2+34*check_k-48
    lower_difference = 28*(k-1)+48-Q(cutoff, 6*k*(k+1))
    upper_difference = 28*k+48-Q(cutoff, 6*(k+1)*(k+2))
    assert lower_difference == -Q(37456, 51615) < 0
    assert upper_difference == Q(4324988, 52173) > 0
    log_upper = 30*Q(347, 500)
    assert log_upper == Q(1041, 50)
    assert 30*Q(2, 3) == 20
    formal = Q(2048, 625)*(1+log_upper)*(1+(log_upper-Q(49, 20))/2)/2**15
    assert formal == Q(2222367, 100000000)
    gap = Q(2, 3*(k+1))
    assert gap == Q(1, 279)
    coefficient = Q(1, 36)-formal-gap
    constant = 7+4*mass+Q(105, 36)
    margin = coefficient*cutoff-constant
    assert coefficient == Q(6106623, 3100000000) > 0
    assert constant == Q(23298935, 12)
    assert margin == Q(25220858289079, 145312500) > 0
    budget = Q(cutoff-105, 36)
    assert budget >= 1 and cutoff > 2112
    assert Q(cutoff-9, 4) == 9*budget+24
    margins = {
        'first_core': cutoff-32*budget-328,
        'second_core': cutoff-16*budget-252,
        'local_size': cutoff-36*budget-105,
        'late_three_column': 3*cutoff-16*budget-143,
    }
    assert margins['first_core'] == Q(cutoff-2112, 9) > 0
    assert margins['second_core'] == Q(5*cutoff-1848, 9) > 0
    assert margins['local_size'] == 0
    assert margins['late_three_column'] == Q(23*cutoff-867, 9) > 0
    return {
        'cutoff': cutoff, 'power_of_two': 30, 'sqrt_cutoff': 2**15,
        'gap_K': k, 'gap_mass': mass, 'gap_mass_terms': terms,
        'gap_K_is_exact_integer_minimizer_at_cutoff': True,
        'left_discrete_difference': str(lower_difference),
        'right_discrete_difference': str(upper_difference),
        'formal_memory_coefficient': str(formal),
        'long_gap_coefficient': str(gap),
        'memory_margin_coefficient': str(coefficient),
        'memory_margin_constant': str(constant),
        'memory_margin_at_cutoff': str(margin),
        'memory_budget_at_cutoff': str(budget),
        'core_and_terminal_margins_at_cutoff': {name: str(value) for name, value in margins.items()},
        'cutoff_improvement_factor_from_2_power_44': 2**14,
    }


def check_imported_reports():
    checked = []
    for name in (
        'results/odd_pulse_conductor_refinement.json',
        'results/odd_pulse_balanced_orbit_cover.json',
        'results/odd_pulse_balanced_orbit_cover_independent_review.json',
        'results/odd-pulse-same-orbit-arithmetic-balanced-review.json',
    ):
        report = json.loads((ROOT/name).read_text())
        bindings = report['source_sha256']
        for source, expected in bindings.items():
            assert digest(source) == expected, source
        checked.append({'path': name, 'sha256': digest(name),
                        'source_bindings_checked': len(bindings),
                        'historical_entry_point_rerun': False})
    return checked


def main():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2189
    rationals = rational_certificates()
    gaps = unit_gap_controls()
    frequencies = odd_frequency_controls()
    constants = exact_memory_constants()
    predecessors = check_imported_reports()
    sources = (
        'docs/odd-pulse-adaptive-memory-bound.md',
        'scripts/validate_odd_pulse_adaptive_memory_bound.py',
        'docs/odd-pulse-boundary-contact-constraints.md',
        'docs/odd-pulse-lifted-memory.md',
        'docs/odd-pulse-character-bound.md',
        'docs/odd-pulse-conductor-refinement.md',
        'docs/odd-pulse-conductor-refinement-review.md',
        'results/odd_pulse_conductor_refinement.json',
        'docs/odd-pulse-balanced-orbit-cover.md',
        'docs/odd-pulse-balanced-orbit-cover-review.md',
        'docs/odd-pulse-same-orbit-arithmetic-balanced-review.md',
        'results/odd_pulse_balanced_orbit_cover_certificate.json',
        'results/odd_pulse_balanced_orbit_cover.json',
        'results/odd_pulse_balanced_orbit_cover_independent_review.json',
        'results/odd-pulse-same-orbit-arithmetic-balanced-review.json',
        'docs/odd-two-critical-reset.md',
    )
    report = {
        'status': 'adaptive_memory_unit_gap_and_odd_frequency_cutoff_verified',
        'theorems': {
            'unit_gap_mass': 'V_K=14K^2+34K-48; E<=1+V_K+floor(n/(K+1)) for nonrepeating unit arcs with n<ord_N(2)',
            'uniform_gap_growth': 'O(n^(2/3))',
            'formal_memory': '(32/pi^2)*sqrt(N)*(1+ln N)*(1+ln(P/2)/2)+3',
            'all_history_memory': '|s_t|<(N-105)/36 for qualifying N>=2^30',
            'uniform_auxiliary_extinction': 'every qualifying reference N>=2^30, either relative root parity, by J-1',
            'balanced_cover_composition_has_no_length_lower_bound': True,
        },
        'rational_certificates': rationals, 'unit_gap_controls': gaps,
        'odd_frequency_controls': frequencies, 'exact_constants': constants,
        'predecessor_report_checks': predecessors,
        'summary': {
            'selected_unit_congruences': len(gaps['selected_controls']),
            'negative_controls': len(gaps['negative_controls']),
            'selected_antipodal_orbits': len(frequencies),
            'new_gap_terms': len(constants['gap_mass_terms']),
            'predecessor_reports': len(predecessors),
            'predecessor_source_bindings_checked': sum(row['source_bindings_checked'] for row in predecessors),
        },
        'all_previous_boundary_histories_allowed': True,
        'finite_controls_used_as_unbounded_proof': False,
        'floating_point_arithmetic_used': False,
        'numerical_trigonometry_used': False,
        'discovery_solver_used': False,
        'new_raw_scan_or_tail_replay_performed': False,
        'broad_modulus_scan_performed': False,
        'historical_test_suites_rerun': False,
        'all_odd_bases_settled': False,
        'earlier_local_window_unreachability_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'independent_review_of_this_proof_recorded': False,
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_direct_bindings': 2189,
        'preserved_unique_non_overview_paths': 2173,
        'source_sha256': {name: digest(name) for name in sources},
    }
    assert preserve(baseline) == 2189
    assert digest(BASELINE) == BASELINE_SHA
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'],
                      'uniform_qualifying_cutoff': '2^30', **report['summary']}))


if __name__ == '__main__':
    main()
