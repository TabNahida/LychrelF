#!/usr/bin/env python3
"""Exact parity, local phase, CRT obstruction, and opposite-sign family checks.

No broad prime or base scan, large orbit, or raw-tail replay is used.
The all-parameter proofs are in the accompanying English document.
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

BASELINE = 'results/conductor_pulse_checkpoint_verification.json'
BASELINE_SHA = '69ebc8ef9fbbc81bdea6cc2e8d95a8b7d7d2835eb2a73ff9a286c8b88e5c3bc6'
PROOF = 'docs/odd-pulse-local-phase-arithmetic.md'
SCRIPT = 'scripts/validate_odd_pulse_local_phase_arithmetic.py'
REPORT = 'results/odd_pulse_local_phase_arithmetic.json'
CERTIFICATE = 'results/odd_pulse_memory_certificate.json.gz'
CERTIFICATE_SHA = '812b2f22dfa20839de28a1a4a8fc80b2c8c82a71ae8543d6a9bcf78e37f7e617'
VALIDATION = 'results/odd_pulse_memory_validation.json'
VALIDATION_SHA = '8b7e1a5522212efd5afd52a45879f51b6212976fb0525c9ebaf9eb23a6cdebab'


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def jacobi(value, modulus):
    assert modulus > 0 and modulus % 2 == 1
    value %= modulus
    sign = 1
    while value:
        while value % 2 == 0:
            value //= 2
            if modulus % 8 in (3, 5):
                sign = -sign
        value, modulus = modulus, value
        if value % 4 == modulus % 4 == 3:
            sign = -sign
        value %= modulus
    return sign if modulus == 1 else 0


def parity_table():
    rows = []
    for residue in range(5, 240, 16):
        if gcd(residue, 15) != 1:
            continue
        assert jacobi(-2, residue) == -1
        symbol = jacobi(15, residue)
        by_formula = (1 if residue % 12 == 1 else -1)*(1 if residue % 5 in (1, 4) else -1)
        assert symbol == by_formula
        assert jacobi(3*pow(5, -1, residue), residue) == symbol
        rows.append({'N_mod_240': residue, 'b_mod_120': (residue-7)//2 % 120,
                     'jacobi_15': symbol,
                     'relative_root_parity_under_qualifying_hypotheses': 'odd' if symbol == 1 else 'even'})
    assert [r['N_mod_240'] for r in rows if r['jacobi_15'] == 1] == [53, 181, 197, 229]
    assert [r['N_mod_240'] for r in rows if r['jacobi_15'] == -1] == [37, 101, 133, 149]
    prime_classes = [a for a in range(1, 60, 4) if gcd(a, 15) == 1 and
                     (1 if a % 12 == 1 else -1)*(1 if a % 5 in (1, 4) else -1) == 1]
    assert prime_classes == [1, 17, 49, 53]
    return rows, prime_classes


def prime_certificate(p, order, factors, exponent, lifting_coefficient=None):
    assert all(p % divisor for divisor in range(2, isqrt(p)+1))
    assert pow(-2, order, p) == 1
    remaining = order
    for q in factors:
        assert q >= 2 and all(q % divisor for divisor in range(2, isqrt(q)+1))
        assert remaining % q == 0
        while remaining % q == 0:
            remaining //= q
    assert remaining == 1
    quotient_residues = [pow(-2, order//q, p) for q in factors]
    assert all(x != 1 for x in quotient_residues)
    ratio = 3*pow(5, -1, p) % p
    assert pow(-2, exponent, p) == ratio
    odd_part, valuation = p-1, 0
    while odd_part % 2 == 0:
        odd_part //= 2
        valuation += 1
    G, R = pow(-2, odd_part, p), pow(ratio, odd_part, p)
    assert pow(G, 2, p) == p-1 and pow(G, 4, p) == 1
    signatures = [pow(G, j, p) for j in range(4)]
    assert len(set(signatures)) == 4 and R == signatures[exponent % 4]
    if lifting_coefficient is not None:
        assert 0 < lifting_coefficient < p
        assert pow(-2, order, p*p) == 1+lifting_coefficient*p
    return {'prime': p, 'primality_last_trial_divisor': isqrt(p),
            'order': order, 'order_prime_divisors': factors,
            'order_quotient_residues': quotient_residues,
            'critical_logarithm': exponent, 'critical_logarithm_mod_4': exponent % 4,
            'two_adic_valuation_of_p_minus_one': valuation,
            'odd_cofactor_of_p_minus_one': odd_part,
            'generator_signature': G, 'critical_ratio_signature': R,
            'jacobi_15': jacobi(15, p),
            'lifting_coefficient': lifting_coefficient,
            'five_to_order_residue': pow(5, order, p)}


def fixed_arithmetic():
    rows = [prime_certificate(137, 68, [2, 17], 13),
            prime_certificate(6661, 2220, [2, 3, 5, 37], 1560, 1751),
            prime_certificate(8389, 2796, [2, 3, 233], 790, 7849)]
    assert rows[0]['generator_signature'] == rows[0]['critical_ratio_signature'] == 37
    assert pow(37, 2, 137) == 136 and rows[0]['jacobi_15'] == 1
    assert rows[1]['critical_ratio_signature'] == 1
    assert rows[2]['critical_ratio_signature'] == 8388
    assert rows[2]['order_quotient_residues'] == [8388, 7697, 4096]
    assert rows[2]['five_to_order_residue'] == 691 != 1
    assert rows[1]['five_to_order_residue'] == 5312 != 1
    common_phase = [j for j in range(4) if all(
        pow(row['generator_signature'], j, row['prime']) == row['critical_ratio_signature']
        for row in rows[1:])]
    assert common_phase == []
    assert pow(5, 1665, 6661) == 1
    assert 8389 % 16 == 5 and [pow(8389, k, 16) for k in range(1, 5)] == [5, 9, 13, 1]
    assert 8389 > 2**13 and 8389**5 > 2**65 > 2**44
    assert Fraction(2796, 8389) > Fraction(1, 1024)
    return rows, {'incompatible_prime_divisors': [6661, 8389],
                  'candidate_global_phases_modulo_four': common_phase,
                  'all_positive_factor_exponents_excluded': True,
                  'additional_factors_cannot_remove_obstruction': True,
                  'odd_root_factor_137_excluded_at_every_exponent': True,
                  'two_primary_signature_is_not_full_membership': {
                      'modulus': 6661, 'unit': 5, 'signature': 1,
                      'unit_to_H_order': 5312}}


def archived_bridge():
    assert digest(CERTIFICATE) == CERTIFICATE_SHA
    assert digest(VALIDATION) == VALIDATION_SHA
    data = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    validation = json.loads((ROOT/VALIDATION).read_text())
    assert validation['status'] == 'odd_pulse_memory_independently_verified'
    assert validation['certificate_sha256'] == CERTIFICATE_SHA
    assert validation['exact_tail_from_reset_superset'] is True
    for name, expected in data['source_hashes'].items():
        assert digest(name) == expected, name
    matches = [row for row in data['controls'] if row['base'] == 4191]
    assert len(matches) == 1
    row = matches[0]
    assert row['pair_count'] == 2796 and row['critical_phases'] == [789, 2187]
    assert row['complement_first_site'] is False
    assert (row['start_phase'], row['extinction_phase'], row['target_phase']) == (791, 803, 2185)
    layers = row['layers']
    assert [layer['phase'] for layer in layers] == list(range(791, 804))
    assert all(layer['states'] for layer in layers[:-1]) and layers[-1]['states'] == []
    assert len(layers[0]['states']) == 2
    assert 803-789 == 14 < 2185-789-1 == 1395
    return {'exponent': 1, 'base': 4191, 'modulus': 8389,
            'critical_absolute_phases': row['critical_phases'],
            'absolute_seed_boundary': 791, 'absolute_extinction_boundary': 803,
            'absolute_target_boundary': 2185, 'relative_extinction_phase': 14,
            'relative_target_boundary': 1396,
            'archived_tail_layer_sizes': [len(layer['states']) for layer in layers],
            'complete_incoming_seed_superset': True,
            'new_raw_replay_performed': False,
            'certificate': CERTIFICATE, 'certificate_sha256': CERTIFICATE_SHA,
            'validation': VALIDATION, 'validation_sha256': VALIDATION_SHA}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=ROOT/REPORT)
    args = parser.parse_args()
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2140
    paths = set(baseline['inherited_non_overview_files_sha256']) | set(baseline['new_files_sha256'])
    assert len(paths) == 2125
    table, prime_classes = parity_table()
    arithmetic, exclusions = fixed_arithmetic()
    bridge = archived_bridge()
    names = (PROOF, SCRIPT, BASELINE, CERTIFICATE, VALIDATION,
             'docs/odd-pulse-critical-root-cocycle.md', 'docs/odd-pulse-root-window.md',
             'docs/odd-pulse-character-bound.md', 'docs/odd-pulse-conductor-refinement.md',
             'docs/odd-pulse-antipodal-cutoff.md', 'results/odd_pulse_antipodal_cutoff.json',
             'docs/odd-pulse-antipodal-cutoff-review.md',
             'docs/odd-pulse-memory.md', 'docs/odd-pulse-memory-review.md',
             'docs/odd-prime-power-families.md', 'docs/odd-pulse-family-extinction.md',
             'docs/odd-two-critical-reset.md',
             'docs/odd-pulse-short-orbit-symbolic-obstructions.md')
    check_text((PROOF, SCRIPT))
    report = {
        'status': 'local_phase_arithmetic_and_8389_family_exact_checks_passed',
        'parity_theorem': 'Under qualifying hypotheses, odd relative root parity iff Jacobi(15,N)=+1.',
        'parity_modulus_classes': table,
        'odd_root_prime_factor_classes_mod_60': prime_classes,
        'local_signature_theorem': 'For p-1=2^a*q with q odd, (3/5)^q=(-2)^(e*q); the phase e mod4 is common at all primes.',
        'odd_root_signature_theorem': 'All local ratio signatures equal one common sign, +1 or -1.',
        'fixed_prime_certificates': arithmetic, 'unbounded_exclusions': exclusions,
        'opposite_sign_family': {'modulus': '8389^k', 'exponents': 'all positive k=1 modulo 4',
                                 'order': '2796*8389^(k-1)', 'critical_logarithm_mod_4': 2,
                                 'common_signature': -1, 'relative_root_parity': 'odd',
                                 'analytic_extinction_exponents': 'all qualifying k>=5',
                                 'extinction_for_all_qualifying_exponents': True,
                                 'latest_extinction_boundary': 'J-1',
                                 'third_normalized_reset_proved': True,
                                 'fourth_avoiding_prefix_chain_excluded': True},
        'archived_base_case': bridge,
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_direct_bindings': 2140,
        'preserved_unique_non_overview_paths': 2125,
        'new_general_short_odd_orbit_extinction_asserted': False,
        'phase_sign_is_an_odd_root_obstruction_asserted': False,
        'local_signatures_suffice_for_full_membership_asserted': False,
        'new_power_scale_order_lower_bound_asserted': False,
        'earlier_local_root_window_unreachability_asserted': False,
        'broad_prime_or_base_scan_performed': False,
        'large_reference_orbit_enumerated': False,
        'new_raw_tail_replay_performed': False,
        'inherited_test_suites_rerun': False,
        'ordinary_lychrel_existence_asserted': False,
        'unrestricted_auxiliary_termination_asserted': False,
        'source_sha256': {name: digest(name) for name in names},
    }
    args.output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], 'output': str(args.output),
                      'fixed_prime_certificates': len(arithmetic), 'residue_classes': len(table),
                      'preserved_bindings': 2140, 'preserved_paths': 2125}))


if __name__ == '__main__':
    main()
