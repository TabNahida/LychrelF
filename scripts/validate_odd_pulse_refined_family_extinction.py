#!/usr/bin/env python3
"""Check exact constants and the archived bridge for the 6661 family.

The unbounded proof is in the companion document. This checker performs
no raw transition replay, large orbit enumeration, or inherited test run.
"""
import argparse
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.check_scalar_pulse_checkpoint import check_text
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/character_pulse_checkpoint_verification.json'
CHECKPOINT_SHA = '967fba9402a0fd7a2e5f1845a8cd446596677dd1ca221d0acce9765ab70f94a7'
CERTIFICATE = 'results/odd_pulse_memory_certificate.json.gz'
CERTIFICATE_SHA = '812b2f22dfa20839de28a1a4a8fc80b2c8c82a71ae8543d6a9bcf78e37f7e617'
VALIDATION = 'results/odd_pulse_memory_validation.json'
VALIDATION_SHA = '8b7e1a5522212efd5afd52a45879f51b6212976fb0525c9ebaf9eb23a6cdebab'
PROOF = 'docs/odd-pulse-refined-family-extinction.md'
SCRIPT = 'scripts/validate_odd_pulse_refined_family_extinction.py'
REPORT = 'results/odd_pulse_refined_family_extinction.json'


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def family_arithmetic():
    p, order = 6661, 2220
    assert isqrt(p) == 81
    assert all(p % divisor for divisor in range(2, isqrt(p)+1))
    assert order == 4*3*5*37
    expected = [6660, 5312, 2144, 3468]
    for g in (-2, 2):
        assert pow(g, order, p) == 1
        residues = [pow(g, order//q, p) for q in (2, 3, 5, 37)]
        assert residues == expected
        assert pow(g, order, p*p) == 1+1751*p
    assert pow(-2, 1560, p) == 3*pow(5, -1, p) % p
    assert pow(5, order, p) == 5312 != 1
    assert p % 16 == 5
    assert [pow(p, k, 16) for k in range(1, 5)] == [5, 9, 13, 1]
    gcds = [gcd(pow(2, j, p)-1, p) for j in range(2, 65)]
    assert gcds == [1]*63
    mass = sum((28*j+21)*d for j, d in zip(range(2, 65), gcds))
    assert mass == 14*64**2+35*64-49 == 59535
    assert 16*order > p and 3*order < p
    assert p > 2**12
    return {'prime': p, 'primality_trial_division_last_divisor': isqrt(p),
            'order_of_both_signed_two_generators': order,
            'order_quotient_primes': [2, 3, 5, 37],
            'order_quotient_residues': expected,
            'nonzero_lifting_coefficient': 1751,
            'critical_coordinate_exponent_modulo_order': 1560,
            'positivity_obstruction_residue': 5312,
            'qualifying_exponents': 'all positive k=1 modulo 4',
            'reference_length': '2220*6661^(k-1)',
            'reference_length_to_modulus_ratio': str(Fraction(order, p)),
            'signed_root_visit_parity': 'odd',
            'fixed_gap_cutoff': 64, 'short_gap_gcd_checks': len(gcds),
            'exact_gap_mass_at_every_exponent': mass}


def exact_constants():
    cutoff, root_cutoff = 2**60, 2**30
    assert root_cutoff**2 == cutoff
    derivative_upper = -Fraction(1, 2)+Fraction(1, 31)+Fraction(1, 32)
    assert derivative_upper < 0
    log_product_upper = 61*62
    formal_coefficient = Fraction(16*log_product_upper, root_cutoff)
    assert formal_coefficient == Fraction(1891, 33554432) < Fraction(1, 1024)
    memory_coefficient = Fraction(1, 64)-Fraction(1, 1024)-Fraction(2, 195)
    memory_constant = 7+4*59535+Fraction(9, 64)
    assert memory_coefficient == Fraction(877, 199680) > Fraction(1, 256)
    assert memory_constant == Fraction(15241417, 64) < 2**18
    assert cutoff*memory_coefficient > memory_constant
    density_lower = Fraction(1, 256)-Fraction(265, 256*cutoff)-Fraction(2, root_cutoff)
    assert density_lower > Fraction(1, 512)
    discrepancy_coefficient = Fraction(4*log_product_upper, root_cutoff)
    visit_coefficient = Fraction(1, 32768)-discrepancy_coefficient
    assert visit_coefficient == Fraction(17640, 2**30) > 0
    assert cutoff*visit_coefficient > Fraction(3, 512)
    examples = []
    for k in (5, 9):
        modulus = 6661**k
        length = 2220*6661**(k-1)
        assert modulus > cutoff and 16*length > modulus and 3*length < modulus
        assert modulus % 16 == 5 and length % 8 == 4
        examples.append({'exponent': k, 'modulus_decimal': str(modulus),
                         'reference_length_decimal': str(length),
                         'covered_by_analytic_inequalities': True,
                         'reference_orbit_enumerated': False})
    return {'modulus_cutoff': 'N>=2^60', 'cutoff_decimal': str(cutoff),
            'logarithm_bounds_used': '1/2<log(2)<1',
            'logarithmic_derivative_upper': str(derivative_upper),
            'formal_character_bound': '16*sqrt(N)*(1+log N)*(2+log N)+3',
            'formal_cutoff_coefficient': str(formal_coefficient),
            'formal_memory_upper_bound': 'N/1024+3',
            'actual_memory_upper_bound': 'N/1024+238147+2N/195',
            'memory_margin_coefficient': str(memory_coefficient),
            'memory_margin_constant': str(memory_constant),
            'actual_memory_conclusion': '|s_t|<m/16 for every history, 2<=t<=J',
            'unit_density_lower_at_cutoff': str(density_lower),
            'unit_density_conclusion': 'U/phi(N)>1/512',
            'interval_discrepancy_bound': '4*sqrt(N)*(1+log N)*(2+log N)',
            'visit_margin_coefficient': str(visit_coefficient),
            'visit_margin_at_cutoff': str(cutoff*visit_coefficient-Fraction(3, 512)),
            'selected_even_phases': '2,4,...,P-6',
            'last_possible_extinction_boundary': 'P-3=J-1',
            'formerly_uncovered_analytic_examples': examples}


def archived_base_case():
    assert digest(CERTIFICATE) == CERTIFICATE_SHA
    assert digest(VALIDATION) == VALIDATION_SHA
    certificate = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    validation = json.loads((ROOT/VALIDATION).read_text())
    assert validation['status'] == 'odd_pulse_memory_independently_verified'
    assert validation['certificate'] == CERTIFICATE
    assert validation['certificate_sha256'] == CERTIFICATE_SHA
    assert validation['exact_tail_from_reset_superset'] is True
    assert validation['control_bases'] == 19
    for name, expected in certificate['source_hashes'].items():
        assert digest(name) == expected, name
    rows = [row for row in certificate['controls'] if row['base'] == 3327]
    assert len(rows) == 1
    row = rows[0]
    assert row['pair_count'] == 2220 and row['critical_phases'] == [449, 1559]
    assert row['complement_first_site'] is True
    assert (row['start_phase'], row['target_phase'], row['extinction_phase']) == (451, 1557, 462)
    layers = row['layers']
    assert [layer['phase'] for layer in layers] == list(range(451, 463))
    assert layers[0]['states'] == [[1, 0, 0, 831], [1, 0, 1, 831]]
    assert all(layer['states'] for layer in layers[:-1])
    assert layers[-1]['states'] == []
    relative_extinction = row['extinction_phase']-row['critical_phases'][0]
    relative_target = row['target_phase']-row['critical_phases'][0]
    assert relative_extinction == 13 < relative_target-1 == 1107
    assert relative_target == row['pair_count']//2-2 == 1108
    return {'exponent': 1, 'base': 3327, 'modulus': 6661, 'parameter_m': 1663,
            'reference_length': 2220, 'half_period': 1110,
            'critical_absolute_phases': row['critical_phases'],
            'complement_first_site': True, 'absolute_seed_boundary': 451,
            'absolute_extinction_boundary': 462, 'absolute_target_boundary': 1557,
            'relative_extinction_phase': relative_extinction,
            'relative_target_boundary': relative_target,
            'archived_tail_layer_sizes': [len(layer['states']) for layer in layers],
            'complete_incoming_seed_superset': True,
            'previous_independent_validation_imported': True,
            'new_raw_replay_performed': False,
            'certificate': CERTIFICATE, 'certificate_sha256': CERTIFICATE_SHA,
            'validation': VALIDATION, 'validation_sha256': VALIDATION_SHA}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=ROOT/REPORT)
    args = parser.parse_args()
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    baseline = json.loads((ROOT/CHECKPOINT).read_text())
    bindings = preserve(baseline)
    paths = set(baseline['inherited_non_overview_files_sha256']) | set(baseline['new_files_sha256'])
    assert bindings == 2111 and len(paths) == 2097
    arithmetic = family_arithmetic()
    constants = exact_constants()
    archived = archived_base_case()
    sources = (PROOF, SCRIPT, CHECKPOINT, CERTIFICATE, VALIDATION,
               'docs/odd-pulse-character-bound.md', 'results/odd_pulse_character_bound.json',
               'docs/odd-pulse-long-orbit-extinction.md', 'results/odd_pulse_long_orbit_extinction.json',
               'docs/odd-pulse-boundary-contact-constraints.md',
               'docs/odd-pulse-boundary-contact-review.md',
               'results/odd_pulse_boundary_contact_constraints_validation.json',
               'docs/odd-pulse-lifted-memory.md', 'docs/odd-pulse-critical-root-cocycle.md',
               'docs/odd-pulse-root-window.md', 'docs/odd-pulse-memory.md',
               'docs/odd-pulse-memory-review.md', 'docs/odd-pulse-family-extinction.md',
               'docs/odd-two-critical-reset.md')
    check_text((PROOF, SCRIPT))
    result = {
        'status': 'refined_6661_family_extinction_exact_checks_passed',
        'theorem': {'family': 'N=6661^k for all positive k=1 modulo 4',
                    'base': '(N-7)/2', 'analytic_range': 'every qualifying k>=5',
                    'archived_finite_bridge': 'k=1, relative extinction at phase 13',
                    'extinction_boundary': 'at most J-1',
                    'signed_root_visit_parity': 'odd'},
        'family_arithmetic': arithmetic, 'exact_constants': constants,
        'archived_base_case': archived,
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_direct_bindings': bindings,
        'preserved_unique_non_overview_paths': len(paths),
        'all_positive_qualifying_6661_exponents_proved': True,
        'arbitrary_prior_boundary_histories_allowed': True,
        'third_normalized_reset_for_this_family_proved': True,
        'fourth_avoiding_prefix_chain_for_this_family_excluded': True,
        'mathematical_unbounded_proof_written': True,
        'finite_checks_used_as_unbounded_proof': False,
        'all_qualifying_odd_bases_extinction_asserted': False,
        'odd_local_window_unreachability_asserted': False,
        'new_raw_tail_replay_performed': False,
        'large_reference_orbit_enumerated': False,
        'inherited_test_suites_rerun': False,
        'floating_point_arithmetic_used': False,
        'unrestricted_auxiliary_termination_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'source_sha256': {name: digest(name) for name in sources},
    }
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'output': str(args.output),
                      'preserved_bindings': bindings, 'preserved_paths': len(paths)}))


if __name__ == '__main__':
    main()
