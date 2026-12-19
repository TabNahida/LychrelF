"""Bind reviewed conductor, antipodal, family, and short-orbit proof packages.

Preserve the character-pulse baseline and verify the new reports and reviews
without rerunning historical tests, broad scans, or raw-tail replays.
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

BASELINE = 'results/character_pulse_checkpoint_verification.json'
BASELINE_SHA = '967fba9402a0fd7a2e5f1845a8cd446596677dd1ca221d0acce9765ab70f94a7'
MANIFEST = 'results/conductor_pulse_checkpoint_verification.json'
PAPER = 'docs/odd-pulse-conductor-research-continuation.md'
AUDIT = 'docs/odd-pulse-conductor-integration-audit.md'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
PACKAGES = (
    ('docs/odd-pulse-conductor-refinement.md',
     'scripts/validate_odd_pulse_conductor_refinement.py',
     'results/odd_pulse_conductor_refinement.json',
     'docs/odd-pulse-conductor-refinement-review.md'),
    ('docs/odd-pulse-refined-family-extinction.md',
     'scripts/validate_odd_pulse_refined_family_extinction.py',
     'results/odd_pulse_refined_family_extinction.json',
     'docs/odd-pulse-refined-family-review.md'),
    ('docs/odd-pulse-robust-interval-union.md',
     'scripts/validate_odd_pulse_robust_interval_union.py',
     'results/odd_pulse_robust_interval_union.json',
     'docs/odd-pulse-robust-interval-union-review.md'),
    ('docs/odd-pulse-antipodal-cutoff.md',
     'scripts/validate_odd_pulse_antipodal_cutoff.py',
     'results/odd_pulse_antipodal_cutoff.json',
     'docs/odd-pulse-antipodal-cutoff-review.md'),
    ('docs/odd-pulse-short-orbit-symbolic-obstructions.md',
     'scripts/odd-pulse-short-orbit-symbolic-controls.py',
     'results/odd-pulse-short-orbit-symbolic-controls.json',
     'docs/odd-pulse-short-orbit-symbolic-review.md'),
    ('docs/odd-pulse-short-orbit-cover-attempt.md',
     'scripts/odd-pulse-short-orbit-cover-controls.py',
     'results/odd-pulse-short-orbit-cover-controls.json',
     'docs/odd-pulse-short-orbit-cover-review.md'),
)
REPORTS = tuple(p[2] for p in PACKAGES)
REVIEWS = tuple(p[3] for p in PACKAGES)
SCOPE = {
    'goal': 'Continue odd-base proof research; the research goal remains active.',
    'qualifying_class': 'Stationary-positive, two-critical, valuation-two odd-base references; N=2b+7, L=ord_N(-2).',
    'even_root': 'Every qualifying even-root N>=2^28 has complete first-pulse extinction by J-1.',
    'either_parity': 'Every qualifying N>=2^44 with L>=N/1024 has complete first-pulse extinction by J-1.',
    'general_length': 'At N>=2^44, L>(200/3)sqrt(N)(1+ln N)+50/3 suffices for either root parity.',
    'odd_family': 'N=6661^k for every positive k=1 modulo four; k>=5 analytic and k=1 from a frozen complete seed-superset certificate.',
    'formal_memory': '8sqrt(N)(1+ln N)(2+ln N)+3, by conductor absorption.',
    'actual_memory': '|s_t|<m/16 throughout the usable half-arc at N>=2^44, without a lower length bound.',
    'local_theorem': 'The expanded four-interval union includes every boundary history and uses the exact seed-memory class modulo four.',
    'counting': 'Antipodal symmetry gives an exact half-orbit count and removes the time Fourier logarithm.',
    'composition': 'Third normalized reset and fourth avoiding-chain exclusion hold in the same complete necessary L-pair inverse-prefix relation under each extinction theorem.',
    'symbolic': 'Two full limiting survivor branches, a separate antipodal example, and signed-coset packing are proved with no actual critical-seed reachability claim.',
    'cover_obstruction': 'A modulus-17 limiting coset and the uniformly nonqualifying family 17*4^q+5 obstruct weakened cover arguments only.',
    'unproved': 'Uniform coverage of remaining small moduli and short odd-root orbits, unrestricted all-width entry, arbitrary auxiliary termination, and ordinary Lychrel existence.',
    'temporal_limit': 'Extinction by J-1 does not imply unreachability of an earlier local root window.',
}


def inherited():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2111
    old = set(baseline['inherited_non_overview_files_sha256']) | set(baseline['new_files_sha256'])
    assert len(old) == 2097
    old |= OVERVIEWS | {BASELINE}
    assert old <= inventory()
    return old


def check_reports():
    reports, source_count = [], 0
    for note, script, name, review in PACKAGES:
        data = json.loads((ROOT/name).read_text())
        assert note in data['source_sha256'] and script in data['source_sha256']
        for source, expected_hash in data['source_sha256'].items():
            assert digest(source) == expected_hash, (name, source)
            source_count += 1
        assert (ROOT/review).exists()
        reports.append(data)

    conductor, family, union, cutoff, symbolic, cover = reports
    assert conductor['status'] == 'conductor_absorption_and_lower_cutoffs_exact_controls_passed'
    assert conductor['summary'] == {
        'conductor_absorption_cases': 66, 'local_order_moduli': 5,
        'gcd_identity_controls': 640, 'negative_hypothesis_controls': 2,
        'gap_mass_terms': 42}
    assert conductor['exact_constants']['even_cutoff_power_of_two'] == 28
    assert conductor['gap_mass_upper_bounds']['sums'] == {'23': 130970, '43': 56976822}
    for flag in ('all_previous_boundary_histories_allowed',
                 'third_reset_and_fourth_avoiding_exclusion_under_hypotheses'):
        assert conductor[flag] is True
    for flag in ('finite_controls_used_as_unbounded_proof', 'floating_point_arithmetic_used',
                 'all_smaller_even_root_moduli_checked', 'all_short_odd_root_orbits_settled',
                 'earlier_local_window_unreachability_asserted',
                 'new_raw_scan_or_tail_replay_performed', 'ordinary_lychrel_existence_asserted'):
        assert conductor[flag] is False

    assert family['status'] == 'refined_6661_family_extinction_exact_checks_passed'
    assert family['theorem']['family'] == 'N=6661^k for all positive k=1 modulo 4'
    assert family['theorem']['archived_finite_bridge'] == 'k=1, relative extinction at phase 13'
    assert family['all_positive_qualifying_6661_exponents_proved'] is True
    assert family['arbitrary_prior_boundary_histories_allowed'] is True
    assert family['third_normalized_reset_for_this_family_proved'] is True
    assert family['fourth_avoiding_prefix_chain_for_this_family_excluded'] is True
    for flag in ('finite_checks_used_as_unbounded_proof', 'all_qualifying_odd_bases_extinction_asserted',
                 'odd_local_window_unreachability_asserted', 'new_raw_tail_replay_performed',
                 'large_reference_orbit_enumerated', 'inherited_test_suites_rerun',
                 'floating_point_arithmetic_used', 'unrestricted_auxiliary_termination_asserted',
                 'ordinary_lychrel_existence_asserted'):
        assert family[flag] is False

    assert union['status'] == 'expanded_robust_interval_and_antipodal_counting_verified'
    assert union['summary'] == {
        'parameter_cases': 22072, 'complete_raw_sources': 710752,
        'raw_edges': 1420584, 'initial_boundary_sources': 9184,
        'initial_exceptional_sources': 2080, 'intermediate_boundary_rows': 1480,
        'lower_reference_cases': 5136, 'upper_reference_cases': 16936}
    assert len(union['antipodal_counting_controls']) == 4
    for flag in ('all_prior_boundary_histories_allowed', 'intermediate_ordinary_boundary_targets_allowed'):
        assert union[flag] is True
    for flag in ('unconditional_all_odd_base_extinction_asserted', 'ordinary_lychrel_existence_asserted'):
        assert union[flag] is False

    assert cutoff['status'] == 'antipodal_cutoff_composition_exact_constants_verified'
    assert cutoff['theorems']['relative_length'] == 'N>=2^44 and L>=N/1024'
    assert cutoff['summary'] == {
        'new_mass_terms': 50, 'nontrivial_mass_terms': 8, 'negative_controls': 2,
        'predecessor_reports': 2, 'predecessor_source_bindings_checked': 21}
    assert cutoff['finite_gap_mass']['total_mass'] == 1108095590
    constants = cutoff['exact_constants']
    assert constants['cutoff_power_of_two'] == 44
    assert constants['relative_length_denominator'] == 1024
    for key in ('memory_margin_at_cutoff', 'density_margin_above_six_over_twenty_five',
                'relative_length_counting_margin_at_cutoff'):
        assert Fraction(constants[key]) > 0
    assert constants['negative_controls']['negative_margin_interpreted_as_dynamics_counterexample'] is False
    assert cutoff['all_previous_boundary_histories_allowed'] is True
    assert cutoff['third_reset_and_fourth_avoiding_exclusion_under_hypotheses'] is True
    for flag in ('memory_bound_uses_length_lower_bound', 'finite_controls_used_as_unbounded_proof',
                 'floating_point_arithmetic_used', 'all_odd_bases_settled',
                 'earlier_local_window_unreachability_asserted', 'new_raw_scan_or_tail_replay_performed',
                 'historical_test_suites_rerun', 'ordinary_lychrel_existence_asserted'):
        assert cutoff[flag] is False
    # The producer predates the separately bound independent review.
    assert cutoff['independent_review_of_this_composition_recorded'] is False

    assert symbolic['status'] == 'short_orbit_symbolic_and_packing_controls_passed'
    assert len(symbolic['affine_return_branches']) == 2
    assert len(symbolic['selected_periodic_word_controls']) == 7
    assert len(symbolic['antipodal_cycle']['rows']) == 12
    assert symbolic['signed_coset_packing']['weighted_lower_bound_for_P'] == 28
    assert symbolic['infinite_branch_language_proved_in_note'] is True
    assert symbolic['unbounded_packing_proved_in_note'] is True
    for flag in ('finite_base_raw_path_constructed', 'critical_seed_reachability_proved',
                 'uniform_extinction_proved_or_disproved', 'ordinary_lychrel_existence_asserted',
                 'archived_suites_rerun', 'base_scan_performed'):
        assert symbolic[flag] is False

    assert cover['status'] == 'short_orbit_cover_obstruction_controls_passed'
    assert [row['q'] for row in cover['selected_prefix_controls']] == [2, 3, 5, 10, 20]
    assert 2*sum(len(row['rows']) for row in cover['selected_prefix_controls']) == 150
    assert cover['unbounded_prefix_avoidance_proved_in_note'] is True
    assert cover['unbounded_odd_root_exclusion_proved_in_note'] is True
    for flag in ('qualifying_extinction_counterexample_asserted',
                 'all_actual_odd_root_cosets_proved_to_meet_region', 'raw_pulse_replay_performed',
                 'archived_suites_rerun', 'broad_base_scan_performed'):
        assert cover[flag] is False
    assert source_count == 63
    return source_count


def check_reviews():
    count = 0
    pattern = r'\|\s*`?([^|`\n]+?)`?\s*\|\s*`?([0-9a-f]{64})`?\s*\|'
    for note, script, report, review in PACKAGES:
        bindings = re.findall(pattern, (ROOT/review).read_text())
        assert len(bindings) >= 3, review
        assert {note, script, report} <= {name.strip() for name, _ in bindings}
        for name, expected_hash in bindings:
            assert digest(name.strip()) == expected_hash, (review, name)
            count += 1
    assert count == 28
    return count


def expected():
    old = inherited()
    sources = check_reports()
    reviews = check_reviews()
    names = inventory()-{MANIFEST}
    additions = names-old
    planned = {name for package in PACKAGES for name in package}
    planned |= {PAPER, AUDIT, 'scripts/check_conductor_pulse_checkpoint.py'}
    assert additions == planned, ('unexpected inventory delta', additions ^ planned)
    check_text(additions | OVERVIEWS)
    subprocess.run(['git', 'diff', '--check'], cwd=ROOT, check=True)
    return {
        'status': 'conductor_pulse_delta_checkpoint_verified',
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_direct_bindings': 2111,
        'preserved_unique_non_overview_paths': 2097,
        'scope': SCOPE,
        'inherited_baseline_tests': 1254,
        'inherited_previous_delta_tests': [28, 21, 14, 7],
        'inherited_suites_rerun': False, 'new_unittest_modules': [],
        'source_bound_validation_reports': len(REPORTS),
        'validation_source_bindings_checked': sources,
        'independent_proof_reviews_complete': True,
        'reviewed_source_bindings_checked': reviews,
        'mathematical_proof_assistant_certificate_asserted': False,
        'historical_raw_replays_rerun_at_integration': False,
        'proof_reviews_sha256': {name: digest(name) for name in REVIEWS},
        'validation_reports_sha256': {name: digest(name) for name in REPORTS},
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
                      'manifest_sha256': digest(MANIFEST),
                      'new_files': len(data['new_files']),
                      'validation_reports': len(REPORTS),
                      'preserved_bindings': 2111}))


if __name__ == '__main__':
    main()
