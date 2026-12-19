"""Exact constants for the conductor/robust-union pulse-extinction cutoff.

This checks new arithmetic and existing report bindings without rerunning
any predecessor raw-tail replay, arithmetic scan, or test suite.
"""
from fractions import Fraction
from hashlib import sha256
from math import factorial
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
BASELINE = 'results/character_pulse_checkpoint_verification.json'
BASELINE_SHA = '967fba9402a0fd7a2e5f1845a8cd446596677dd1ca221d0acce9765ab70f94a7'
REPORT = 'results/odd_pulse_antipodal_cutoff.json'


def gap_term(k):
    """Use only the reviewed local-order bound, with no factorization."""
    if k % 4:
        odd_factor = None
        bound = 1
    else:
        odd_factor = k//4
        while odd_factor % 2 == 0:
            odd_factor //= 2
        numerator = 2**(2*odd_factor)+1
        assert numerator % 5 == 0
        bound = numerator//5
    weight = 28*k+21
    return {'k': k, 'h_if_multiple_of_four': odd_factor,
            'gcd_upper_bound': bound, 'weight': weight,
            'weighted_upper_bound': weight*bound,
            'excess_above_unit_bound': weight*(bound-1)}


def finite_mass():
    terms = [gap_term(k) for k in range(2, 52)]
    mass = sum(row['weighted_upper_bound'] for row in terms)
    unit_mass = sum(row['weight'] for row in terms)
    excess = sum(row['excess_above_unit_bound'] for row in terms)
    assert unit_mass == 14*51**2+35*51-49 == 38150
    assert mass == unit_mass+excess == 1108095590
    nontrivial = [row for row in terms if row['gcd_upper_bound'] > 1]
    assert [row['k'] for row in nontrivial] == [12, 20, 24, 28, 36, 40, 44, 48]
    assert [row['excess_above_unit_bound'] for row in nontrivial] == [
        4284, 118524, 8316, 2637180, 53948412, 232764, 1051091580, 16380]
    return {'cutoff': 51, 'terms': terms, 'unit_mass': unit_mass,
            'excess_mass': excess, 'total_mass': mass}


def constants(mass):
    cutoff = 2**44
    sqrt_cutoff = 2**22
    exp_lower = sum(Fraction(7, 10)**j/factorial(j) for j in range(5))
    assert exp_lower == Fraction(482921, 240000) > 2
    log_upper = 44*Fraction(7, 10)
    assert log_upper == Fraction(154, 5)
    assert 44*Fraction(1, 2) > 8
    assert -Fraction(1, 2)+Fraction(1, 9)+Fraction(1, 10) < 0
    assert -Fraction(1, 2)+Fraction(1, 1+22) < 0

    formal = 8*(1+log_upper)*(2+log_upper)/sqrt_cutoff
    assert formal == Fraction(6519, 3276800)
    gap = Fraction(4, 6*(51+1))
    assert gap == Fraction(1, 78)
    memory_coefficient = Fraction(1, 64)-formal-gap
    memory_constant = 7+4*mass+Fraction(9, 64)
    memory_margin = memory_coefficient*cutoff-memory_constant
    assert memory_coefficient == Fraction(104159, 127795200) > 0
    assert memory_constant == Fraction(283672471497, 64)
    assert memory_margin == Fraction(618138337458553, 62400) > 0
    half_base = Fraction(cutoff-9, 4)
    assert half_base >= 55
    assert half_base >= 9*(half_base/16)+24

    density = Fraction(31, 128)-Fraction(855, 128*cutoff)-Fraction(4, sqrt_cutoff)
    density_margin = density-Fraction(6, 25)
    assert density == Fraction(545355619892393, 2251799813685248)
    assert density_margin == Fraction(123091615198337, 56294995342131200) > 0
    assert Fraction(16)/Fraction(6, 25) == Fraction(200, 3)
    assert Fraction(4)/Fraction(6, 25) == Fraction(50, 3)
    count_coefficient = Fraction(6, 25*4096)-4*(1+log_upper)/sqrt_cutoff
    count_margin = count_coefficient*cutoff-1
    assert count_coefficient == Fraction(741, 26214400) > 0
    assert count_margin == Fraction(12431917031, 25) > 0

    next_term = gap_term(52)
    mass52 = mass+next_term['weighted_upper_bound']
    assert next_term['gcd_upper_bound'] == 13421773
    assert mass52 == 20932054311
    failed_memory = (Fraction(1, 64)-formal-Fraction(4, 6*53))*cutoff
    failed_memory -= 7+4*mass52+Fraction(9, 64)
    assert failed_memory == Fraction(-16570161877502207, 254400) < 0
    failed_count = Fraction(6, 25*8192)-4*(1+log_upper)/sqrt_cutoff
    assert failed_count == Fraction(-27, 26214400) < 0
    return {
        'cutoff': cutoff, 'cutoff_power_of_two': 44,
        'sqrt_cutoff': sqrt_cutoff,
        'exp_7_over_10_five_term_lower': str(exp_lower),
        'log_cutoff_upper': str(log_upper),
        'formal_memory_coefficient': str(formal),
        'long_gap_coefficient': str(gap),
        'memory_margin_coefficient': str(memory_coefficient),
        'memory_margin_constant': str(memory_constant),
        'memory_margin_at_cutoff': str(memory_margin),
        'unit_density_lower_at_cutoff': str(density),
        'density_margin_above_six_over_twenty_five': str(density_margin),
        'general_length_sqrt_log_coefficient': '200/3',
        'general_length_additive_constant': '50/3',
        'relative_length_denominator': 1024,
        'relative_length_counting_coefficient': str(count_coefficient),
        'relative_length_counting_margin_at_cutoff': str(count_margin),
        'negative_controls': {
            'K52_mass': mass52,
            'K52_memory_margin_at_cutoff': str(failed_memory),
            'L_ge_N_over_2048_counting_coefficient': str(failed_count),
            'negative_margin_interpreted_as_dynamics_counterexample': False,
        },
    }


def verify_prerequisite_reports(masses):
    names = (
        'results/odd_pulse_conductor_refinement.json',
        'results/odd_pulse_robust_interval_union.json',
    )
    checked = []
    for name in names:
        report = json.loads((ROOT/name).read_text())
        bindings = report['source_sha256']
        for source, expected in bindings.items():
            assert sha256((ROOT/source).read_bytes()).hexdigest() == expected, source
        if 'conductor' in name:
            for cutoff in (23, 43):
                prefix_mass = sum(row['weighted_upper_bound'] for row in masses['terms']
                                  if row['k'] <= cutoff)
                assert prefix_mass == report['gap_mass_upper_bounds']['sums'][str(cutoff)]
        else:
            assert report['baseline_sha256'] == BASELINE_SHA
        checked.append({'path': name, 'sha256': sha256((ROOT/name).read_bytes()).hexdigest(),
                        'source_bindings_checked': len(bindings),
                        'predecessor_validation_entry_point_rerun': False})
    return checked


def main():
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    masses = finite_mass()
    exact = constants(masses['total_mass'])
    predecessors = verify_prerequisite_reports(masses)
    sources = (
        'docs/odd-pulse-antipodal-cutoff.md',
        'scripts/validate_odd_pulse_antipodal_cutoff.py',
        'docs/odd-pulse-conductor-refinement.md',
        'docs/odd-pulse-conductor-refinement-review.md',
        'scripts/validate_odd_pulse_conductor_refinement.py',
        'results/odd_pulse_conductor_refinement.json',
        'docs/odd-pulse-robust-interval-union.md',
        'scripts/validate_odd_pulse_robust_interval_union.py',
        'results/odd_pulse_robust_interval_union.json',
        'docs/odd-pulse-boundary-contact-constraints.md',
        'docs/odd-pulse-lifted-memory.md',
        'docs/odd-two-critical-reset.md',
    )
    report = {
        'status': 'antipodal_cutoff_composition_exact_constants_verified',
        'theorems': {
            'memory': '|s_t|<m/16 for every actual history at N>=2^44',
            'length': 'L>(200/3)*sqrt(N)*(1+ln N)+50/3 at N>=2^44',
            'sharper_length': 'L>(16*sqrt(N)*(1+ln N)+4)/(31/128-855/(128*N)-4/sqrt(N)) at N>=2^44',
            'relative_length': 'N>=2^44 and L>=N/1024',
            'extinction_by': 'J-1',
            'root_parities': 'either',
        },
        'finite_gap_mass': masses, 'exact_constants': exact,
        'predecessor_report_checks': predecessors,
        'summary': {'new_mass_terms': len(masses['terms']),
                    'nontrivial_mass_terms': sum(row['gcd_upper_bound'] > 1 for row in masses['terms']),
                    'negative_controls': 2,
                    'predecessor_reports': len(predecessors),
                    'predecessor_source_bindings_checked': sum(row['source_bindings_checked'] for row in predecessors)},
        'all_previous_boundary_histories_allowed': True,
        'memory_bound_uses_length_lower_bound': False,
        'third_reset_and_fourth_avoiding_exclusion_under_hypotheses': True,
        'finite_controls_used_as_unbounded_proof': False,
        'floating_point_arithmetic_used': False,
        'all_odd_bases_settled': False,
        'earlier_local_window_unreachability_asserted': False,
        'new_raw_scan_or_tail_replay_performed': False,
        'historical_test_suites_rerun': False,
        'ordinary_lychrel_existence_asserted': False,
        'independent_review_of_this_composition_recorded': False,
        'baseline_sha256': BASELINE_SHA,
        'source_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
    }
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], **report['summary']}))


if __name__ == '__main__':
    main()
