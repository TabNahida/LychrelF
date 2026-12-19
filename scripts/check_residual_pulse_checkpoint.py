"""Bind the lower uniform cutoff, complete bounded orders, and raw bridges.

Check saved exact evidence, source hashes, scope, and the new inventory.
Do not rerun producers, raw frontiers, or historical test suites.
"""
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
import argparse
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.check_scalar_pulse_checkpoint import check_text, digest, inventory
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/balanced_pulse_checkpoint_verification.json'
BASELINE_SHA = '4ebf9a1dc4286607ffb21bc8c1eacbcb0926771698e9bfb8684ac1d12c8f9b18'
MANIFEST = 'results/residual_pulse_checkpoint_verification.json'
PAPER = 'docs/odd-pulse-residual-research-continuation.md'
AUDIT = 'docs/odd-pulse-residual-integration-audit.md'
CHECKER = 'scripts/check_residual_pulse_checkpoint.py'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
PACKAGES = (
    ('docs/odd-pulse-adaptive-memory-bound.md',
     'scripts/validate_odd_pulse_adaptive_memory_bound.py',
     'results/odd_pulse_adaptive_memory_bound.json'),
    ('docs/odd-pulse-adaptive-memory-half-character.md',
     'scripts/validate_odd_pulse_adaptive_memory_half_character.py',
     'results/odd_pulse_adaptive_memory_half_character.json'),
    ('docs/odd-pulse-residual-arithmetic.md',
     'scripts/odd-pulse-residual-arithmetic-controls.py',
     'results/odd-pulse-residual-arithmetic-controls.json'),
    ('docs/odd-pulse-budgeted-finite-bridge.md',
     'scripts/validate_odd_pulse_budgeted_finite_bridge.py',
     'results/odd_pulse_budgeted_finite_bridge.json'),
    ('docs/odd-pulse-budget-memory-review.md',
     'scripts/odd-pulse-budget-memory-review.py',
     'results/odd-pulse-budget-memory-review.json'),
    ('docs/odd-pulse-budget-memory-review-half.md',
     'scripts/odd-pulse-budget-memory-review-half.py',
     'results/odd-pulse-budget-memory-review-half.json'),
    ('docs/odd-pulse-residual-arithmetic-review.md',
     'scripts/review_odd_pulse_residual_arithmetic.py',
     'results/odd_pulse_residual_arithmetic_independent_review.json'),
    ('docs/odd-pulse-residual-arithmetic-bridge-review.md',
     'scripts/odd-pulse-residual-arithmetic-bridge-review.py',
     'results/odd-pulse-residual-arithmetic-bridge-review.json'),
)
REPORT_HASHES = (
    '7bfc354bbb5c85ea5d58f509a2c726802d4f29ae562467e7f0d4ae742e3e91c3',
    '2e60553b0542a93e70f8c7977134727421759a4daf0e89e4742635d63418b21d',
    'db141284d9fabfe3a565745352537cd5d25f8c4adb3a89976d2ad718b0e69eb0',
    '79cdd1c8924930016801f91357765cdf8b97ef35f7e1d42f74e65794d33c9612',
    '6cb251cbe33c0b691c4ba679884251eedac2bf0b7c83d7ac68d3d7b71698d130',
    '61771af4165098feca6044b72eccec5d272f3b5ae2f68c46729c58e5cdc54032',
    'f29b2a28e046bedc02558dbc2deaafca1a8281500b87b7c4e57432c8972a8722',
    '3e258f5cb783601b1da7bb69ad637e3ec517596e983c8268c8cf55094877d583',
)
MODULI = [6661, 8389, 9829, 11701, 20101, 23269, 57781, 82021, 484069]
ORDERS = [2220, 2796, 1404, 2340, 6700, 7756, 1284, 5468, 6660]
EMPTY_PHASES = [13, 14, 33, 25, 14, 14, 18, 16, 23]
SCOPE = {
    'goal': 'Continue odd-base proof research; the research goal remains active.',
    'qualifying_class': 'Stationary-positive, two-critical, valuation-two odd-base references, N=2b+7, L=ord_N(-2).',
    'uniform_qualifying_cutoff': 'N>=2^28, either relative root parity, all earlier boundary histories; complete first-site extinction by J-1.',
    'cutoff_improvement_factor_from_2_power_44': 65536,
    'memory': '|s_t|<(N-105)/36 on the usable critical half-arc for every qualifying N>=2^28.',
    'general_budget': 'For N>1280, 1<=S<=min((N-328)/32,(N-105)/36), with actual seed congruence and qualifying odd-root hypotheses.',
    'structural_ingredients': 'Unit-gap gcd cancellation, odd time Fourier support, exact half-character factorization, weighted gap length accounting.',
    'bounded_order': 'Complete qualifying odd-root classification for L<=8004, with no modulus ceiling; exactly nine moduli, all extinct.',
    'minimum_odd_root_order': '1284, attained only at N=57781.',
    'minimum_odd_root_modulus': 6661,
    'mixed_family': 'Every N=109^a*4441^b, a,b>=1 and a+2b=3 modulo four, is qualifying odd-root and has first-site extinction.',
    'composition': 'Third normalized reset and fourth avoiding-chain exclusion in the same necessary L-pair inverse-prefix relation.',
    'remaining_odd_root_range': 'N<2^28 and L>8004; hence L>=8012 and N>24036, after removing previously proved families and cases.',
    'other_open_scope': 'Smaller qualifying even-root instances, other reference classes, all-width entry, unrestricted auxiliary termination, finite-center realization, and earlier-window reachability.',
    'ordinary': 'No new ordinary Lychrel construction follows; previously proved constructions elsewhere in the repository remain valid.',
}


def inherited():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2189
    old = set(baseline['inherited_non_overview_files_sha256']) | set(baseline['new_files_sha256'])
    assert len(old) == 2173
    old |= OVERVIEWS | {BASELINE}
    assert len(old) == 2176 and old <= inventory()
    return old


def flags(data, true=(), false=()):
    for key in true:
        assert data[key] is True, key
    for key in false:
        assert data[key] is False, key


def check_reports():
    reports, counts = [], []
    for (note, script, name), expected_hash in zip(PACKAGES, REPORT_HASHES):
        assert digest(name) == expected_hash, name
        data = json.loads((ROOT/name).read_text())
        assert {note, script} <= set(data['source_sha256']), name
        for source, expected_hash in data['source_sha256'].items():
            assert digest(source) == expected_hash, (name, source)
        counts.append(len(data['source_sha256']))
        reports.append(data)
    assert counts == [16, 12, 10, 12, 14, 12, 13, 5]
    initial, half, arithmetic, bridge, initial_review, half_review, arithmetic_review, raw_review = reports
    assert initial['status'] == 'adaptive_memory_unit_gap_and_odd_frequency_cutoff_verified'
    assert half['status'] == 'half_character_weighted_gap_memory_cutoff_verified'
    for report, cutoff in ((initial, 2**30), (half, 2**28)):
        assert report['baseline_sha256'] == BASELINE_SHA
        assert report['exact_constants']['cutoff'] == cutoff
        flags(report, true=('all_previous_boundary_histories_allowed',), false=(
            'floating_point_arithmetic_used', 'finite_controls_used_as_unbounded_proof',
            'broad_modulus_scan_performed', 'all_odd_bases_settled',
            'ordinary_lychrel_existence_asserted', 'earlier_local_window_unreachability_asserted'))
    assert initial['summary']['predecessor_source_bindings_checked'] == 39
    assert half['previous_report_sha256'] == digest(PACKAGES[0][2])
    constants = half['exact_constants']
    assert constants['weighted_gap_K'] == 167
    assert constants['weighted_gap_mass'] == '2799922/21'
    assert constants['formal_memory_coefficient'] == '2342464219/120000000000'
    margin = Fraction(constants['memory_margin_coefficient'])*2**28-Fraction(constants['memory_margin_constant'])
    assert margin == Fraction(constants['memory_margin_at_cutoff']) == Fraction(506943471155623, 820312500)
    assert margin > 0 and constants['cutoff_improvement_factor_from_2_power_44'] == 65536

    assert initial_review['status'] == 'independent_adaptive_memory_and_general_budget_review_passed'
    assert half_review['status'] == 'independent_half_character_weighted_memory_review_passed'
    assert initial_review['blocking_findings'] == half_review['blocking_findings'] == []
    flags(initial_review, true=('all_history_unit_gap_argument_reviewed',
                               'primitive_normalization_and_odd_support_reviewed',
                               'all_real_moduli_above_cutoff_certified_by_monotonicity',
                               'generic_budget_requires_actual_seed_congruence'))
    flags(half_review, true=('half_character_conductor_assumptions_reviewed',
                            'weighted_gap_all_history_quantifiers_reviewed',
                            'either_root_temporal_composition_reviewed'),
          false=('historical_suites_broad_scans_or_raw_replays_run',))
    assert half_review['uniform_cutoff'] == 2**28
    assert Fraction(half_review['rational_cutoff_controls']['strict_cutoff_margin']) == margin
    assert half_review['summary'] == {
        'imprimitive_half_sum_identities': 6, 'exact_prefix_reductions': 13,
        'paired_frequency_identities': 26, 'weighted_gap_polynomial_controls': 5,
        'relaxed_length_capacity_controls': 6}

    assert arithmetic['status'] == 'bounded_order_classification_and_mixed_prime_extinction_verified'
    classification = arithmetic['classification']
    assert classification['h_bound'] == 2001 and classification['order_bound'] == 8004
    assert classification['counts'] == {
        'congruence': 335, 'divisors': 1680, 'exact_order': 101,
        'gcd_pairs': 2002, 'nontrivial': 527, 'odd_root': 60, 'positive': 9}
    assert [row['N'] for row in classification['accepted']] == MODULI
    assert [row['L'] for row in classification['accepted']] == ORDERS
    assert classification['distinct_factor_primes'] == 184
    assert arithmetic_review['status'] == 'independent_residual_arithmetic_and_family_review_passed'
    assert arithmetic_review['classification']['counts'] == classification['counts']
    assert arithmetic_review['classification']['accepted_moduli'] == MODULI
    assert arithmetic_review['classification']['minimum_qualifying_odd_root_order'] == min(ORDERS) == 1284
    flags(arithmetic_review, false=('authored_classifier_imported', 'historical_suites_or_broad_modulus_scan_rerun'))
    family = arithmetic['mixed_prime_family']
    assert family['order_multiplier'] == 6660 and family['cutoff'] == 2**44
    assert [r['prime'] for r in family['local_prime_certificates']] == [109, 4441]
    assert [(r['a'], r['b']) for r in family['subcutoff_exceptions']] == [(1, 1), (1, 3)]
    assert arithmetic['signed_gcd_insufficiency']['N'] == 3597109
    assert arithmetic['signed_gcd_insufficiency']['residues'] == [8, 4]

    assert bridge['status'] == 'general_budget_and_nine_complete_raw_bridges_verified'
    assert bridge['summary'] == {
        'finite_moduli': 9, 'raw_edges': 2440, 'source_output_pairs_compared': 2472,
        'maximum_frontier_rows': 32, 'latest_empty_phase': 33}
    assert [r['N'] for r in bridge['finite_cases']] == MODULI
    assert [r['first_empty_phase'] for r in bridge['finite_cases']] == EMPTY_PHASES
    for row in bridge['finite_cases']:
        flags(row, true=('complete_seed_superset_enumerated',), false=('boundary_rows_excluded_by_assumption',))
        assert row['first_empty_phase'] <= row['J_minus_1']
        assert row['boundary_frontiers_observed'] == 0
    flags(bridge, true=('general_all_history_budget_theorem_proved_in_note',
                        'bounded_order_exhaustiveness_requires_separate_arithmetic_classification',
                        'new_targeted_raw_replays_performed'), false=(
        'finite_cases_exhaustive_by_this_script_alone', 'historical_census_or_broad_scan_rerun',
        'historical_test_suites_rerun', 'ordinary_lychrel_existence_asserted'))
    assert raw_review['status'] == 'independent_saved_frontier_and_budget_audit_passed'
    assert (raw_review['edges'], raw_review['source_output_pairs'], len(raw_review['cases'])) == (2440, 2472, 9)
    assert raw_review['sources'] == 12
    flags(raw_review, false=('imports_authored_raw_inverter', 'archived_historical_raw_suites_rerun'))
    pattern = r'\|\s*`?([^|`\n]+?)`?\s*\|\s*`?([0-9a-f]{64})`?\s*\|'
    table = re.findall(pattern, (ROOT/PACKAGES[7][0]).read_text())
    assert {name.strip() for name, _ in table} == set(PACKAGES[3])
    for name, value in table:
        assert digest(name.strip()) == value
    return sum(counts), len(table)


def expected():
    old = inherited()
    source_count, table_count = check_reports()
    names = inventory()-{MANIFEST}
    additions = names-old
    planned = {name for package in PACKAGES for name in package} | {PAPER, AUDIT, CHECKER}
    assert additions == planned, ('unexpected inventory delta', additions ^ planned)
    assert len(additions) == 27 and len(names) == 2203
    check_text(additions | OVERVIEWS)
    subprocess.run(['git', 'diff', '--check'], cwd=ROOT, check=True)
    return {
        'status': 'residual_pulse_lower_cutoff_and_bounded_order_checkpoint_verified',
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_direct_bindings': 2189,
        'preserved_unique_non_overview_paths': 2173, 'scope': SCOPE,
        'inherited_baseline_tests': 1254, 'inherited_previous_delta_tests': [28, 21, 14, 7],
        'inherited_suites_rerun': False, 'new_unittest_modules': [],
        'authored_validation_reports': 4, 'independent_checker_reports': 4,
        'validation_source_bindings_checked': source_count,
        'table_review_source_bindings_checked': table_count,
        'independent_proof_reviews_complete': True,
        'complete_either_root_temporal_composition_independently_reviewed': True,
        'proof_assistant_formalization_asserted': False,
        'bounded_order_classification_independently_reconstructed': True,
        'new_targeted_raw_cases': 9, 'new_raw_edges': 2440,
        'complete_source_output_sets_independently_reconstructed': 2472,
        'new_raw_frontiers_independently_replayed': True,
        'raw_replays_or_producers_rerun_at_integration': False,
        'proof_reviews_sha256': {p[0]: digest(p[0]) for p in PACKAGES[4:]},
        'validation_reports_sha256': {p[2]: digest(p[2]) for p in PACKAGES},
        'paper': PAPER, 'paper_sha256': digest(PAPER),
        'integration_audit': AUDIT, 'integration_audit_sha256': digest(AUDIT),
        'inventory_size_excluding_this_manifest': len(names), 'new_files': sorted(additions),
        'inherited_non_overview_files_sha256': {name: digest(name) for name in sorted(old-OVERVIEWS)},
        'new_files_sha256': {name: digest(name) for name in sorted(additions)},
        'overview_documents_sha256': {name: digest(name) for name in sorted(OVERVIEWS)},
        'english_text_and_local_links_checked': True, 'git_diff_check_passed': True,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    data = expected()
    if args.write:
        data['verified_at_utc'] = datetime.now(timezone.utc).isoformat()
        (ROOT/MANIFEST).write_text(json.dumps(data, indent=2)+'\n')
    else:
        saved = json.loads((ROOT/MANIFEST).read_text())
        datetime.fromisoformat(saved.pop('verified_at_utc'))
        assert saved == data, 'checkpoint differs in sources, scope, or inventory'
    print(json.dumps({'status': data['status'], 'manifest': MANIFEST,
                      'manifest_sha256': digest(MANIFEST), 'new_files': len(data['new_files']),
                      'validation_source_bindings': data['validation_source_bindings_checked'],
                      'preserved_bindings': 2189}))


if __name__ == '__main__':
    main()
