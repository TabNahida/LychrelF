"""Bind the uniform balanced-cover theorem and its independent reviews.

Validate saved evidence, source hashes, scope, and the exact new inventory.
Do not rerun producer scans, raw frontiers, or inherited test suites.
"""
from datetime import datetime, timezone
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

BASELINE = 'results/short_orbit_pulse_checkpoint_verification.json'
BASELINE_SHA = 'f29d549c844fd99ff49e829c715bba5ad60acd1ebf3360076b24649a3ec9061e'
MANIFEST = 'results/balanced_pulse_checkpoint_verification.json'
PAPER = 'docs/odd-pulse-balanced-research-continuation.md'
AUDIT = 'docs/odd-pulse-balanced-integration-audit.md'
CERTIFICATE = 'results/odd_pulse_balanced_orbit_cover_certificate.json'
CERTIFICATE_SHA = '257ff27c0b1eefd5d2b49b28bd169b0d87dc54a9a4d6233b32167d3244d75df2'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
PACKAGES = (
    ('docs/odd-pulse-balanced-orbit-cover.md',
     'scripts/validate_odd_pulse_balanced_orbit_cover.py',
     'results/odd_pulse_balanced_orbit_cover.json'),
    ('docs/odd-pulse-same-orbit-arithmetic-bounds.md',
     'scripts/odd-pulse-same-orbit-arithmetic-controls.py',
     'results/odd-pulse-same-orbit-arithmetic-controls.json'),
    ('docs/odd-pulse-four-column-paired-endpoints.md',
     'scripts/odd-pulse-four-column-paired-controls.py',
     'results/odd-pulse-four-column-paired-controls.json'),
    ('docs/odd-pulse-longer-fatal-language.md',
     'scripts/validate_odd_pulse_longer_fatal_language.py',
     'results/odd_pulse_longer_fatal_language.json'),
    ('docs/odd-pulse-balanced-orbit-cover-review.md',
     'scripts/review_odd_pulse_balanced_orbit_cover.py',
     'results/odd_pulse_balanced_orbit_cover_independent_review.json'),
    ('docs/odd-pulse-same-orbit-arithmetic-balanced-review.md',
     'scripts/odd-pulse-same-orbit-arithmetic-balanced-review.py',
     'results/odd-pulse-same-orbit-arithmetic-balanced-review.json'),
    ('docs/odd-pulse-longer-fatal-language-review.md',
     'scripts/odd-pulse-longer-fatal-language-review.py',
     'results/odd-pulse-longer-fatal-language-review.json'),
)
REPORT_HASHES = (
    '3822e9422b8e62f98770933994907bbf687193c80ef1a2bdc7b1a34d9927da59',
    '1187ea53e8c0ee34e66f1ad89b0aa1f5469128bcf9a8c99295484d66c405cb35',
    'f428eca5d6762aa5b5957e1032f92b90d386d90f8a4daadb20cf717ba5763d2a',
    '07c62b6f09e55be98b0ff50b2fcdf417f1cf5d0a0bdb6508b3833a4385be8d5f',
    'ff7515eb010638a496687f6d4bbe30ff17d188e58dd4bf35f1047074bb9b5507',
    'cab65cbb2091885a32afa3169bd4d6ee25f6954b938488e62be3aa58d0b123b9',
    'bc419724e8a0a86ce51aab0dcc0bda56d50eaa46f9374a439fc29b53b6309569',
)
TABLE_REVIEWS = (
    'docs/odd-pulse-same-orbit-arithmetic-review.md',
    'docs/odd-pulse-four-column-paired-endpoints-review.md',
)
SCOPE = {
    'goal': 'Continue odd-base proof research; the research goal remains active.',
    'qualifying_class': 'Stationary-positive, two-critical, valuation-two odd-base references, N=2b+7, L=ord_N(-2).',
    'arithmetic_cover': 'N>1280, gcd(N,30)=1, K=<4>, and 3K=5K imply that 3K/N meets the punctured fatal core.',
    'short_odd_root': 'N>1280 and N>=60L+328 imply complete first-site pulse extinction by J-1.',
    'uniform_qualifying_cutoff': 'N>=2^44, either relative root parity, all earlier boundary histories.',
    'inherited_even_root_cutoff': 'N>=2^28.',
    'composition': 'Third normalized reset and fourth avoiding-chain exclusion in the same necessary L-pair inverse-prefix relation.',
    'certificate': '386 origin-component vertices, 852 nonnegative integer edge costs, four exits with cost one; two independent graph reconstructions.',
    'temporal_review': 'Every terminal phase accounted for; P-4 excluded by punctures and P-6 handled by three columns.',
    'longer_language': 'Exact all-length recurrence, exponential decay, finite-base counting bound, and unbounded nonqualifying full-occupancy antipodal survivors.',
    'arithmetic_support': 'Exact order absorption identity and eventual weighted-squareful/fixed-cofactor extinction; their cutoffs are subsumed by the uniform theorem.',
    'paired_obstruction': 'An unbounded pair avoids F4 but fails root membership and equal bin counts.',
    'remaining': 'Unclassified smaller qualifying moduli, other reference classes, all-width entry, unrestricted auxiliary termination, finite-center realization, and earlier-window reachability.',
    'ordinary': 'No new ordinary Lychrel construction follows; previously proved constructions elsewhere in the repository remain valid.',
}


def inherited():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2156
    old = set(baseline['inherited_non_overview_files_sha256']) | set(baseline['new_files_sha256'])
    assert len(old) == 2145
    old |= OVERVIEWS | {BASELINE}
    assert old <= inventory()
    return old


def flags(data, true=(), false=()):
    for key in true:
        assert data[key] is True, key
    for key in false:
        assert data[key] is False, key


def check_reports():
    reports, source_count = [], 0
    for (note, script, name), expected_hash in zip(PACKAGES, REPORT_HASHES):
        assert digest(name) == expected_hash, name
        data = json.loads((ROOT/name).read_text())
        assert {note, script} <= set(data['source_sha256']), name
        for source, expected in data['source_sha256'].items():
            assert digest(source) == expected, (name, source)
            source_count += 1
        reports.append(data)
    assert source_count == 65
    cover, arithmetic, paired, language, lattice, temporal, language_review = reports
    for data in reports[:4]:
        assert data['baseline_sha256'] == BASELINE_SHA
    assert digest(CERTIFICATE) == CERTIFICATE_SHA
    assert cover['status'] == 'balanced_orbit_integer_certificate_and_uniform_cutoff_verified'
    dual = cover['dual_certificates']['punctured']
    assert [dual[k] for k in ('partition_endpoints', 'safe_open_atoms', 'full_graph_edges',
                             'origin_component_vertices', 'origin_component_edges')] == [1953, 1024, 2160, 386, 852]
    assert dual['origin_nonself_exits'] == 4 and dual['minimum_exit_cost'] == 1
    assert dual['minimum_edge_cost'] == 0
    assert dual['maximum_absolute_potential'] == dual['maximum_absolute_bin_weight'] == 27
    assert sum(c['origin_component_edges'] for c in cover['dual_certificates'].values()) == 1410
    terminal = cover['terminal_and_composition_controls']
    assert terminal['P_minus_6_core_coefficients'] == [41, 89, 169, 217]
    assert terminal['short_orbit_sufficient_condition'] == 'N>1280 and N>=60L+328'
    assert terminal['uniform_qualifying_cutoff_power_of_two'] == 44
    assert int(terminal['overlap_margin_at_uniform_cutoff']) == 964*2**44//1024-328 == 16561393893048
    flags(cover, true=('all_prior_boundary_histories_allowed',
                      'third_reset_and_fourth_avoiding_exclusion_under_hypotheses',
                      'integer_dual_rechecked_without_solver'), false=(
        'floating_point_arithmetic_used', 'all_smaller_qualifying_moduli_checked',
        'earlier_root_window_unreachability_asserted', 'unrestricted_auxiliary_termination_asserted',
        'ordinary_lychrel_existence_asserted', 'historical_suites_or_scans_rerun', 'raw_pulse_replay_performed'))

    assert arithmetic['status'] == 'same_orbit_arithmetic_exact_controls_passed'
    assert len(arithmetic['local_order_controls']) == 28
    assert len(arithmetic['mixed_order_controls']) == 4
    assert len(arithmetic['terminal_residue_classes']) == 16
    flags(arithmetic, true=('weighted_squareful_eventual_extinction_proved',
                           'varying_prime_support_with_bounded_absorption_allowed',
                           'fixed_cofactor_varying_prime_eventual_extinction_proved',
                           'P_minus_6_hit_is_usable_under_stated_margin'), false=(
        'ordinary_lychrel_existence_asserted', 'broad_scan_performed',
        'new_raw_tail_replay_performed', 'inherited_suites_rerun'))
    assert paired['status'] == 'four_column_paired_endpoint_and_family_controls_passed'
    flags(paired, true=('unit_orbit_endpoint_exclusion_proved_in_note',
                       'unbounded_F4_paired_avoidance_proved_in_note'), false=(
        'same_orbit_equality_imposed_on_pair_relaxation', 'qualifying_extinction_counterexample_asserted',
        'actual_odd_root_extinction_proved', 'old_graph_or_old_suites_rerun',
        'raw_pulse_scan_performed', 'broad_base_scan_performed'))

    assert language['status'] == 'longer_fatal_language_decay_and_antipodal_family_verified'
    assert language['summary'] == {
        'unreduced_occupancy_states': 24, 'recurrence_prefix_lengths_checked': 13,
        'fixed_rational_grid_controls': 3, 'longer_raw_fatal_cases': 32,
        'longer_raw_edges': 7680, 'whole_affine_branch_controls': 6,
        'selected_surviving_family_members': 3, 'full_occupancy_cycle_columns_checked': 2100}
    flags(language, true=('all_length_decay_proved_in_note', 'all_history_finite_base_count_proved_in_note',
                          'unbounded_full_occupancy_antipodal_family_proved_in_note'), false=(
        'limiting_survivors_asserted_seed_reachable', 'actual_odd_root_counterexample_asserted',
        'ordinary_lychrel_existence_asserted', 'historical_suites_or_broad_base_scans_rerun'))

    assert lattice['status'] == 'independent_integer_lattice_graph_and_dual_passed'
    assert [lattice[k] for k in ('endpoints', 'safe_atoms', 'edges',
                                'origin_component_vertices', 'origin_component_edges')] == [1953, 1024, 2160, 386, 852]
    assert sum(lattice['cost_histogram'].values()) == 852
    assert lattice['origin_outgoing'] == [{'target': i, 'cost': int(i != 0)} for i in (0, 1, 2, 3, 5)]
    flags(lattice, false=('authored_graph_code_imported', 'optimization_solver_used', 'historical_suite_rerun'))
    assert temporal['status'] == 'punctured_balanced_cover_independent_exact_review_passed'
    assert temporal['certificate_sha256'] == CERTIFICATE_SHA
    graph = temporal['graph_review']
    assert graph['component_states'] == 386 and graph['component_edges'] == 852
    flags(graph, true=('bin_labels_constant_on_entire_atoms',
                       'independent_forward_backward_component_computation', 'altered_exit_potential_rejected'),
          false=('certificate_producer_imported', 'solver_imported'))
    assert temporal['all_large_qualifying_odd_root_bound'] == 'N>=2^44'
    flags(temporal, true=('first_pulse_extinct_by_J_minus_1', 'all_earlier_boundary_histories_included'), false=(
        'ordinary_lychrel_existence_asserted', 'unrestricted_odd_base_extinction_asserted',
        'broad_scan_performed', 'new_raw_tail_replay_performed', 'inherited_suites_rerun'))
    assert language_review['status'] == 'independent_longer_fatal_language_review_passed'
    assert language_review['authored_report_source_bindings_checked'] == 11
    assert language_review['family_controls']['complete_occupancy_columns_checked'] == 2100
    assert language_review['saved_raw_controls'] == {'saved_case_guards_checked': 32, 'raw_frontiers_replayed': False}
    flags(language_review, false=('authored_validator_imported', 'historical_suites_or_graphs_rerun'))
    return source_count


def check_table_reviews():
    count = 0
    pattern = r'\|\s*`?([^|`\n]+?)`?\s*\|\s*`?([0-9a-f]{64})`?\s*\|'
    for package, review in zip(PACKAGES[1:3], TABLE_REVIEWS):
        bindings = re.findall(pattern, (ROOT/review).read_text())
        assert set(package) <= {name.strip() for name, _ in bindings}
        for name, expected in bindings:
            assert digest(name.strip()) == expected, (review, name)
            count += 1
    assert count == 6
    return count


def expected():
    old = inherited()
    source_count = check_reports()
    review_count = check_table_reviews()
    names = inventory()-{MANIFEST}
    additions = names-old
    planned = {name for package in PACKAGES for name in package}
    planned |= set(TABLE_REVIEWS) | {CERTIFICATE, PAPER, AUDIT, 'scripts/check_balanced_pulse_checkpoint.py'}
    assert additions == planned, ('unexpected inventory delta', additions ^ planned)
    assert len(additions) == 27
    check_text(additions | OVERVIEWS)
    subprocess.run(['git', 'diff', '--check'], cwd=ROOT, check=True)
    review_notes = [p[0] for p in PACKAGES[4:]] + list(TABLE_REVIEWS)
    return {
        'status': 'balanced_pulse_uniform_cutoff_checkpoint_verified',
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_direct_bindings': 2156,
        'preserved_unique_non_overview_paths': 2145, 'scope': SCOPE,
        'inherited_baseline_tests': 1254, 'inherited_previous_delta_tests': [28, 21, 14, 7],
        'inherited_suites_rerun': False, 'new_unittest_modules': [],
        'authored_validation_reports': 4, 'independent_checker_reports': 3,
        'validation_source_bindings_checked': source_count,
        'table_review_source_bindings_checked': review_count,
        'independent_proof_reviews_complete': True,
        'main_certificate_independent_graph_reconstructions': 2,
        'complete_temporal_composition_independently_reviewed': True,
        'proof_assistant_formalization_asserted': False,
        'new_raw_examples_authored': 32, 'new_raw_edges_authored': 7680,
        'new_raw_frontiers_independently_replayed': False,
        'historical_raw_replays_rerun_at_integration': False,
        'proof_reviews_sha256': {name: digest(name) for name in review_notes},
        'validation_reports_sha256': {p[2]: digest(p[2]) for p in PACKAGES},
        'certificate': CERTIFICATE, 'certificate_sha256': digest(CERTIFICATE),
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
                      'preserved_bindings': 2156}))


if __name__ == '__main__':
    main()
