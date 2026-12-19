"""Exact controls for half-character factorization and weighted gap memory."""
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from pathlib import Path
import json

from validate_binary_guarded_returns import preserve

ROOT = Path(__file__).resolve().parents[1]
BASELINE = 'results/balanced_pulse_checkpoint_verification.json'
BASELINE_SHA = '4ebf9a1dc4286607ffb21bc8c1eacbcb0926771698e9bfb8684ac1d12c8f9b18'
REPORT = 'results/odd_pulse_adaptive_memory_half_character.json'


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def factor(n):
    factors, p = {}, 2
    while p*p <= n:
        while n % p == 0:
            factors[p] = factors.get(p, 0)+1
            n //= p
        p += 1
    if n > 1:
        factors[n] = factors.get(n, 0)+1
    return factors


def half_prefix_controls():
    controls = []
    for conductor, modulus in ((13, 13), (13, 13**2), (13, 13*37),
                               (13, 13**2*37**2), (13, 13*37*109),
                               (37, 13*37**2), (13*37, 13**2*37**2*109)):
        assert modulus % conductor == 0
        primes = factor(modulus)
        conductor_primes = factor(conductor)
        assert all(p >= 13 and p % 4 == 1 for p in primes)
        assert conductor % 4 == 1 and conductor >= 13
        missing = sorted(set(primes)-set(conductor_primes))
        divisors = [1]
        for p in missing:
            divisors += [p*d for d in divisors]
        reductions = []
        for divisor in sorted(divisors):
            assert (modulus//divisor) % conductor == 0
            multiplier = modulus//(divisor*conductor)
            assert multiplier % 2 == 1
            prefix = (modulus-1)//(2*divisor)
            assert prefix == (conductor*multiplier-1)//2
            periods, remainder = divmod(prefix, conductor)
            assert periods == (multiplier-1)//2
            assert remainder == (conductor-1)//2
            reductions.append({'d': divisor, 'odd_multiplier': multiplier,
                               'complete_periods': periods, 'remainder': remainder})
        assert 4**len(missing)*conductor <= modulus
        controls.append({'N': modulus, 'q': conductor, 'missing_primes': missing,
                         'prefix_reductions': reductions,
                         'conductor_absorption_squared_left': 4**len(missing)*conductor})
    return controls


def paired_frequency_counts():
    controls = []
    for conductor in (13, 37, 169, 481):
        a = (conductor-1)//4
        assert conductor == 4*a+1
        odds = list(range(1, 2*a+1, 2))
        evens = list(range(2, 2*a+1, 2))
        assert len(odds) == len(evens) == a
        even_chord_sum = sum(Q(2*h, conductor) for h in evens)
        assert even_chord_sum == Q(conductor, 8)+Q(1, 4)-Q(3, 8*conductor)
        normalized_even = even_chord_sum/conductor
        assert normalized_even == Q(1, 8)+Q(1, 4*conductor)-Q(3, 8*conductor**2)
        assert normalized_even < Q(1, 8)+Q(1, 4*conductor) <= Q(15, 104) < Q(3, 20)
        odd_harmonic = sum(Q(1, h) for h in odds)
        controls.append({'q': conductor, 'a': a, 'odd_frequencies': a,
                         'even_frequencies': a,
                         'even_chord_sum': str(even_chord_sum),
                         'normalized_even_chord_sum': str(normalized_even),
                         'odd_harmonic_sum': str(odd_harmonic)})
    assert Q(8, 25)*Q(2, 3)+Q(3, 20) == Q(109, 300)
    assert Q(16, 25)*4*2 == Q(128, 25)
    assert Q(109, 300)/Q(8, 25) == Q(109, 96)
    return controls


def weighted_gap_controls():
    controls = []
    for k in (1, 2, 3, 5, 12, 51, 167, 1000):
        mass = sum(28*j+20 for j in range(2, k+1))
        length_mass = sum(j*(28*j+20) for j in range(2, k+1))
        weighted = sum(Q(k+1-j, k+1)*(28*j+20) for j in range(2, k+1))
        assert mass == 14*k*k+34*k-48
        assert length_mass == Q(28, 3)*k**3+24*k*k+Q(44, 3)*k-48
        assert weighted == mass-Q(length_mass, k+1)
        assert weighted == Q(14, 3)*k*k+Q(58, 3)*k-48+Q(48, k+1)
        controls.append({'K': k, 'mass_V': mass, 'length_mass_T': length_mass,
                         'weighted_mass_W': str(weighted)})
    gap_multisets = ((), (2,), (2, 2, 3, 5, 7), (3, 3, 6, 8, 11, 19))
    charges = []
    for lengths in gap_multisets:
        n = sum(lengths)
        for k in (1, 2, 3, 5, 11):
            short_charge = sum(1-Q(j, k+1) for j in lengths if j <= k)
            bound = Q(n, k+1)+short_charge
            assert len(lengths) <= bound
            charges.append({'gaps': list(lengths), 'K': k,
                            'length_budget': n, 'charged_gap_bound': str(bound)})
    assert Q(14**3*9, 42**3) == Q(1, 3)
    return {'polynomial_controls': controls, 'length_charge_controls': charges,
            'leading_coefficient_ratio_cubed': '1/3'}


def cutoff_constants():
    cutoff, k = 2**28, 167
    log_upper = 28*Q(347, 500)
    assert log_upper == Q(2429, 125)
    assert 28*Q(2, 3) > 18
    derivative_upper = -Q(1, 2)+Q(1, 18)+Q(1, 17)
    assert derivative_upper < 0
    formal = Q(128, 25)*(Q(8, 25)*log_upper+Q(109, 300))
    formal *= 1+(log_upper-Q(49, 20))/2
    formal /= 2**14
    assert formal == Q(2342464219, 120000000000)
    weighted = Q(14, 3)*k*k+Q(58, 3)*k-48+Q(48, k+1)
    assert weighted == Q(2799922, 21)
    gap = Q(2, 3*(k+1))
    assert gap == Q(1, 252)
    coefficient = Q(1, 36)-formal-gap
    constant = 7+4*weighted+Q(105, 36)
    margin = coefficient*cutoff-constant
    assert coefficient == Q(3602750467, 840000000000) > 0
    assert constant == Q(14933195, 28)
    assert margin == Q(506943471155623, 820312500) > 0
    differences = [Q(28*j+72, 3)-Q(cutoff+288, 6*(j+1)*(j+2))
                   for j in (k-1, k)]
    assert differences == [-Q(224194, 10521), Q(73418, 10647)]
    assert differences[0] < 0 < differences[1]
    budget = Q(cutoff-105, 36)
    margins = {
        'first_core': cutoff-32*budget-328,
        'second_core': cutoff-16*budget-252,
        'local_size': cutoff-36*budget-105,
        'late_three_column': 3*cutoff-16*budget-143,
        'even_root_barrier': Q(cutoff-25, 4)-budget,
    }
    assert margins['first_core'] == Q(cutoff-2112, 9) > 0
    assert margins['second_core'] == Q(5*cutoff-1848, 9) > 0
    assert margins['local_size'] == 0
    assert margins['late_three_column'] == Q(23*cutoff-867, 9) > 0
    assert margins['even_root_barrier'] == Q(2*cutoff-30, 9) > 0
    return {
        'cutoff': cutoff, 'power_of_two': 28, 'sqrt_cutoff': 2**14,
        'log_cutoff_upper': str(log_upper),
        'formal_memory_coefficient': str(formal),
        'weighted_gap_K': k, 'weighted_gap_mass': str(weighted),
        'long_gap_coefficient': str(gap),
        'memory_margin_coefficient': str(coefficient),
        'memory_margin_constant': str(constant),
        'memory_margin_at_cutoff': str(margin),
        'K_is_exact_integer_minimizer_at_cutoff': True,
        'adjacent_minimizer_differences': list(map(str, differences)),
        'monotonicity_derivative_upper': str(derivative_upper),
        'composition_margins_at_cutoff': {name: str(value) for name, value in margins.items()},
        'cutoff_improvement_factor_from_2_power_44': 2**16,
    }


def main():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2189
    previous = 'results/odd_pulse_adaptive_memory_bound.json'
    predecessor = json.loads((ROOT/previous).read_text())
    assert predecessor['status'] == 'adaptive_memory_unit_gap_and_odd_frequency_cutoff_verified'
    for name, expected in predecessor['source_sha256'].items():
        assert digest(name) == expected, name
    half_controls = half_prefix_controls()
    frequency_controls = paired_frequency_counts()
    weighted_controls = weighted_gap_controls()
    exact = cutoff_constants()
    sources = (
        'docs/odd-pulse-adaptive-memory-half-character.md',
        'scripts/validate_odd_pulse_adaptive_memory_half_character.py',
        'docs/odd-pulse-adaptive-memory-bound.md',
        'scripts/validate_odd_pulse_adaptive_memory_bound.py',
        previous,
        'docs/odd-pulse-character-bound.md',
        'docs/odd-pulse-conductor-refinement.md',
        'docs/odd-pulse-centered-root-criterion.md',
        'docs/odd-pulse-boundary-contact-constraints.md',
        'docs/odd-pulse-balanced-orbit-cover.md',
        'results/odd_pulse_balanced_orbit_cover_certificate.json',
        'docs/odd-two-critical-reset.md',
    )
    report = {
        'status': 'half_character_weighted_gap_memory_cutoff_verified',
        'theorems': {
            'exact_half_character_factorization': 'S_chi(N)=S_psi(q)*product_(p|R)(1-psi(p))',
            'odd_half_character_bound': 'sqrt(N)*((8/25)*ln N+109/300)',
            'weighted_exceptional_bound': 'E<=1+W_K+n/(K+1), W_K=(14/3)K^2+(58/3)K-48+48/(K+1)',
            'uniform_all_history_memory': '|s_t|<(N-105)/36 at N>=2^28',
            'uniform_auxiliary_extinction': 'all qualifying references N>=2^28, either relative root parity, by J-1',
        },
        'half_prefix_controls': half_controls,
        'paired_frequency_controls': frequency_controls,
        'weighted_gap_controls': weighted_controls,
        'exact_constants': exact,
        'previous_report': previous, 'previous_report_sha256': digest(previous),
        'previous_report_source_bindings_checked': len(predecessor['source_sha256']),
        'summary': {'selected_imprimitive_cases': len(half_controls),
                    'selected_half_prefix_reductions': sum(len(row['prefix_reductions']) for row in half_controls),
                    'selected_paired_frequency_counts': len(frequency_controls),
                    'weighted_polynomial_controls': len(weighted_controls['polynomial_controls']),
                    'length_charge_controls': len(weighted_controls['length_charge_controls'])},
        'all_previous_boundary_histories_allowed': True,
        'finite_controls_used_as_unbounded_proof': False,
        'floating_point_arithmetic_used': False,
        'numerical_character_or_trigonometry_sampling_used': False,
        'previous_validation_entry_point_rerun': False,
        'historical_test_suites_or_raw_replays_rerun': False,
        'broad_modulus_scan_performed': False,
        'all_odd_bases_settled': False,
        'ordinary_lychrel_existence_asserted': False,
        'unrestricted_auxiliary_termination_asserted': False,
        'earlier_local_window_unreachability_asserted': False,
        'independent_review_of_this_proof_recorded': False,
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_direct_bindings': 2189,
        'preserved_unique_non_overview_paths': 2173,
        'source_sha256': {name: digest(name) for name in sources},
    }
    assert preserve(baseline) == 2189
    assert digest(BASELINE) == BASELINE_SHA
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], 'uniform_qualifying_cutoff': '2^28',
                      **report['summary']}))


if __name__ == '__main__':
    main()
