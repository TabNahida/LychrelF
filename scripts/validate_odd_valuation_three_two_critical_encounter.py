"""Check exact margins and terminal classes for a usable two-critical hit."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/valuation_three_uniform_checkpoint_verification.json'
BASELINE_SHA = '29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee'
NOTE = 'docs/odd-valuation-three-two-critical-encounter.md'
REPORT = 'results/odd_valuation_three_two_critical_encounter.json'
SOURCES = (
    BASELINE, NOTE, 'scripts/validate_odd_valuation_three_two_critical_encounter.py',
    'scripts/validate_binary_guarded_returns.py',
    'docs/odd-valuation-three-local-windows.md',
    'results/odd_valuation_three_local_windows_validation.json',
    'docs/odd-valuation-three-local-memory-mathematical-review.md',
    'results/odd_valuation_three_local_memory_mathematical_review.json',
    'docs/odd-valuation-three-memory-window.md',
    'results/odd_valuation_three_memory_window_validation.json',
    'docs/odd-valuation-three-exceptional-memory.md',
    'docs/odd-valuation-three-exceptional-memory-review.md',
    'docs/odd-valuation-three-formal-memory.md',
    'results/odd_valuation_three_formal_memory.json',
    'docs/odd-valuation-three-formal-memory-completion-review.md',
    'results/odd_valuation_three_formal_memory_completion_review.json',
    'docs/odd-pulse-conductor-refinement.md',
    'docs/odd-pulse-long-orbit-extinction.md',
    'docs/odd-pulse-long-orbit-review.md',
    'docs/odd-pulse-root-window.md',
    'docs/odd-pulse-root-window-review.md',
)


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def add(*pairs):
    return tuple(sum(values) for values in zip(*pairs))


def mul(scalar, pair):
    return tuple(F(scalar)*v for v in pair)


def sub(a, b):
    return add(a, mul(-1, b))


def evaluate(pair, N):
    return pair[0]*N+pair[1]


def band_and_density():
    N, one = (F(1), F(0)), (F(0), F(1))
    memory = mul(F(1, 36), sub(N, mul(105, one)))
    m = mul(F(1, 4), sub(N, mul(9, one)))
    assert m == add(mul(9, memory), mul(24, one))
    low = mul(F(1, 128), add(mul(22, N), mul(8, memory), mul(122, one)))
    high = mul(F(1, 128), add(mul(23, N), mul(-4, memory), one))
    assert low == (F(25, 144), F(111, 144))
    assert high == (F(103, 576), F(57, 576))
    width = sub(high, low)
    integer_count_lower = sub(width, one)
    assert width == (F(1, 192), -F(43, 64))
    assert integer_count_lower == (F(1, 192), -F(321, 192))
    lower_class_clearance = sub(low, mul(3, one))
    upper_class_clearance = sub(add(m, one), high)
    assert upper_class_clearance == (F(41, 576), -F(777, 576))
    assert all(p[0] > 0 and evaluate(p, 2**36) > 0
               for p in (lower_class_clearance, upper_class_clearance))
    lower_envelope_clearance = sub(low, mul(F(11, 64), N))
    upper_envelope_clearance = sub(mul(F(23, 128), N), high)
    assert lower_envelope_clearance == (F(1, 576), F(111, 144))
    assert upper_envelope_clearance == (F(1, 1152), -F(114, 1152))
    assert evaluate(upper_envelope_clearance, 114) == 0
    density_margin = F(1, 192)-F(321, 192*2**36)-F(1, 2**18)-F(1, 193)
    assert density_margin > 0
    # With p=q+7, (p-1)^2-4p=q^2+8q+8 is positive for q>=0.
    prime_margin_polynomial = [8, 8, 1]
    assert all(x > 0 for x in prime_margin_polynomial)
    return {
        'memory_budget_N_constant': list(map(str, memory)),
        'C_band_low_N_constant': list(map(str, low)),
        'C_band_high_N_constant': list(map(str, high)),
        'real_width_N_constant': list(map(str, width)),
        'integer_count_lower_N_constant': list(map(str, integer_count_lower)),
        'lower_class_clearance_N_constant': list(map(str, lower_class_clearance)),
        'upper_class_clearance_N_constant': list(map(str, upper_class_clearance)),
        'lower_envelope_clearance_N_constant': list(map(str, lower_envelope_clearance)),
        'upper_envelope_clearance_N_constant': list(map(str, upper_envelope_clearance)),
        'unit_density_margin_above_1_over_193_at_2pow36': str(density_margin),
        'prime_phi_margin_polynomial_in_p_minus_7': prime_margin_polynomial,
    }


def late_classes():
    records, coefficient_sets = [], [set() for _ in range(4)]
    envelopes = [(44, 46), (210, 212)]
    for residue in range(13, 256, 32):
        for h in range(4):
            denominator = 4**(h+1)
            coefficient = -3*pow(residue, -1, denominator) % denominator
            assert (coefficient*residue+3) % denominator == 0
            scale = 256//denominator
            A, error = coefficient*scale, 3*scale
            coefficient_sets[h].add(A)
            assert 0 < error <= 192
            assert all(A+1 <= left or A >= right for left, right in envelopes)
            records.append({'N_mod_256': residue, 'relative_phase': f'P-{2*h}',
                            'coordinate_denominator': denominator,
                            'coordinate_N_coefficient': coefficient,
                            'scaled_A': A, 'scaled_error_numerator': error,
                            'open_cell_misses_both_envelopes': True})
    assert coefficient_sets == [{64}, {16}, {68, 196},
                                {17, 49, 81, 113, 145, 177, 209, 241}]
    return records


def constants_and_family():
    # Complete-coset positivity uses L/(2*193)>2*sqrt(N)*(1+ln N).
    complete_factor = 2*193*2
    # Prefix positivity uses (L/4-4)/193>2*sqrt(N)*(1+ln N)*(2+ln N).
    prefix_factor = 4*193*2
    assert complete_factor == 772 and prefix_factor == 1544
    ratio_upper = F(772*138, 5*2**19)
    margin = F(1, 16)-ratio_upper
    assert ratio_upper == F(13317, 327680)
    assert margin == F(7163, 327680) > 0
    # The logarithmic derivative of (1+ln x)/sqrt(x) is negative for ln x>1.
    assert -F(1, 2)+F(1, 1+19) < 0
    residues = [pow(6661, k, 32) for k in range(1, 9)]
    assert residues == [5, 25, 29, 17, 21, 9, 13, 1]
    assert 6661 > 2**12 and 12*7 > 38
    assert F(2220, 6661) > F(1, 16)
    return {'complete_coset_length_coefficient': complete_factor,
            'full_frequency_prefix_length_coefficient': prefix_factor,
            'full_frequency_prefix_additive_length_margin': 16,
            'simple_threshold': 2**38,
            'length_ratio_upper_at_threshold': str(ratio_upper),
            'strict_ratio_margin_below_1_over_16': str(margin),
            'family_prime': 6661, 'family_exponent_residue': [7, 8],
            'family_dyadic_residue_cycle': residues,
            'family_L_over_N': str(F(2220, 6661)),
            'family_minimum_binary_lower_exponent': 84,
            'lifted_family_orbits_enumerated': False}


def phase_arithmetic():
    # Coefficients are in P and the constant, with P even.
    safe_start = (1, -8)
    extinction = add(safe_start, (0, 4))
    first_changed_output = (1, -3)
    clearance = sub(first_changed_output, extinction)
    unsafe_end = add((1, -6), (0, 4))
    assert extinction == (1, -4) and clearance == (0, 1)
    assert sub(unsafe_end, first_changed_output) == (0, 1)
    count = (F(1, 2), F(-4))
    assert count == add(mul(F(1, 2), sub(safe_start, (0, 2))), (0, 1))
    return {'latest_safe_even_start': 'P-8', 'latest_extinction_boundary': 'P-4',
            'earliest_second_interval_modified_column': 'P-3',
            'strict_boundary_clearance': 1, 'candidate_start_count': 'P/2-4=L/4-4',
            'discarded_late_starts': ['P-6', 'P-4', 'P-2', 'P'],
            'P_minus_6_four_column_end_is_too_late': True,
            'actual_root_relative_phase': 'L-i1>P',
            'signed_root_landmark_used_as_word_end': False}


def main():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2300
    bands, late = band_and_density(), late_classes()
    constants, phases = constants_and_family(), phase_arithmetic()
    assert preserve(baseline) == 2300
    report = {
        'status': 'two_critical_valuation_three_encounter_exact_margins_verified',
        'separate_mathematical_review_recorded_at_creation': False,
        'scope': 'Stationary-positive two-critical valuation-three first-site length-one two-row tail.',
        'complete_coset_sufficient_condition': 'N>=2^36 and L>772*sqrt(N)*(1+ln N)',
        'full_frequency_sufficient_condition': 'N>=2^36 and L>1544*sqrt(N)*(1+ln N)*(2+ln N)+16',
        'simple_sufficient_condition': 'N>=2^38 and L>=N/16',
        'conclusion': 'Pre^2(P_(1,ell2)) is empty for every ell2=0,1,2,3 before the second modification.',
        'unrestricted_terminal_carries': True,
        'all_earlier_boundary_histories_retained': True,
        'second_site_reset_asserted': False,
        'all_width_entry_theorem_asserted': False,
        'ordinary_lychrel_construction_asserted': False,
        'all_two_critical_nu3_moduli_covered': False,
        'historical_producers_or_root_products_rerun': False,
        'finite_controls_used_as_analytic_proof': False,
        'band_and_unit_density': bands,
        'late_phase_classes': late,
        'sufficient_constants_and_family': constants,
        'phase_scope_audit': phases,
        'summary': {'late_phase_residue_cases': len(late),
                    'distinct_late_phases': 4, 'second_interval_lengths_covered': 4,
                    'finite_family_dyadic_residues': 8},
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_bindings': 2300,
        'source_sha256': {name: digest(name) for name in SOURCES},
    }
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], **report['summary']}))


if __name__ == '__main__':
    main()
