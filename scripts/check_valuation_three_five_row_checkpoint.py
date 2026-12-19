"""Bind the completed fifth-predecessor, center-return, and encounter research.

Only read saved evidence during integration; do not repeat symbolic products.
"""
from datetime import datetime, timezone
from pathlib import Path
import argparse
import gzip
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.check_scalar_pulse_checkpoint import check_text, digest, inventory
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/valuation_three_uniform_checkpoint_verification.json'
BASELINE_SHA = '29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee'
MANIFEST = 'results/valuation_three_five_row_checkpoint_verification.json'
PAPER = 'docs/odd-valuation-three-five-row-research-continuation.md'
AUDIT = 'docs/odd-valuation-three-five-row-integration-audit.md'
CHECKER = 'scripts/check_valuation_three_five_row_checkpoint.py'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
PACKAGES = (
    ('docs/odd-valuation-three-fourth-entry-center-filter.md',
     'scripts/verify_odd_valuation_three_fourth_entry_center_filter.py',
     'results/odd_valuation_three_fourth_entry_center_filter.json'),
    ('docs/odd-valuation-three-fourth-entry-center-filter-review.md',
     'scripts/review_odd_valuation_three_fourth_entry_center_filter.py',
     'results/odd_valuation_three_fourth_entry_center_filter_review.json'),
    ('docs/odd-valuation-three-two-critical-encounter.md',
     'scripts/validate_odd_valuation_three_two_critical_encounter.py',
     'results/odd_valuation_three_two_critical_encounter.json'),
    ('docs/odd-valuation-three-two-critical-encounter-review.md',
     'scripts/review_odd_valuation_three_two_critical_encounter.py',
     'results/odd_valuation_three_two_critical_encounter_review.json'),
    ('docs/odd-valuation-three-finite-remainder.md',
     'scripts/certify_odd_valuation_three_finite_remainder.py',
     'results/odd_valuation_three_finite_remainder_certificate.json'),
    ('docs/odd-valuation-three-finite-remainder-review.md',
     'scripts/validate_odd_valuation_three_finite_remainder.py',
     'results/odd_valuation_three_finite_remainder_validation.json'),
    ('docs/odd-valuation-three-exceptional-depth.md',
     'scripts/certify_odd_valuation_three_exceptional_depth.py',
     'results/odd_valuation_three_exceptional_depth_certificate.json.gz'),
    ('scripts/validate_odd_valuation_three_exceptional_depth.py',
     'results/odd_valuation_three_exceptional_depth_validation.json'),
    ('docs/odd-valuation-three-exceptional-depth-review.md',
     'scripts/review_odd_valuation_three_exceptional_depth.py',
     'results/odd_valuation_three_exceptional_depth_review.json'),
    ('docs/odd-valuation-three-center-return-reduction.md',
     'scripts/verify_odd_valuation_three_center_return_reduction.py',
     'results/odd_valuation_three_center_return_reduction.json'),
    ('docs/odd-valuation-three-center-return-reduction-review.md',
     'scripts/review_odd_valuation_three_center_return_reduction.py',
     'results/odd_valuation_three_center_return_reduction_review.json'),
    ('docs/odd-valuation-three-five-row-paper-review.md',
     'scripts/review_odd_valuation_three_five_row_paper.py',
     'results/odd_valuation_three_five_row_paper_review.json'),
)
SCOPE = {
    'goal': 'Continue odd-base Lychrel research; goal remains active.',
    'single_critical_scope': 'Every stationary-positive odd base with exactly one critical site and v2(b+5)=3.',
    'uniform_complete_P1_fifth_predecessor_empty': True,
    'unique_complete_P1_fourth_predecessor_exception_base': 224691,
    'fifth_depth_sharp_for_necessary_P1_relation': True,
    'actual_five_map_first_entry_constructed': False,
    'six_edge_necessary_chain_penultimate_S': True,
    'conditional_first_entry_from_width_at_least_2L': 5,
    'nonexceptional_conditional_first_entry_bound': 4,
    'loss_then_recovery_excluded': True,
    'exceptional_short_boundary_possible_entry_horizons': [4, 5],
    'exceptional_horizon_five_residual_width': 4,
    'general_minimum_initial_width_proved': False,
    'unconditional_general_all_width_growth_bound_proved': False,
    'D4_short_boundary_exact_center_family': 'q_T=2T(b+1)+1, width3, T odd in1..2m-1.',
    'conditional_center_graph_vertices': 'm',
    'conditional_center_graph_edge_horizon': '2L',
    'center_graph_cycle_equivalent_to_unbounded_finite_seed_S_depth_under_D4': True,
    'acyclic_graph_longest_path_H_bound': 'depth<=H+1+floor(n/(2L-4))',
    'acyclic_graph_sharper_bound': 'depth>=H+2 => n>=2L+(2L-4)(depth-H-2)',
    'base147_complete_graph_edges': 0,
    'base224691_D4_graph_hypotheses_assumed': False,
    'all_bases_graph_acyclicity_proved': False,
    'two_critical_scope': 'First-site length-one two-row tail, every second selected length0..3.',
    'two_critical_sufficient_condition': 'N>=2^36 and L>772*sqrt(N)*(1+ln N)',
    'two_critical_simpler_condition': 'N>=2^38 and L>=N/16',
    'two_critical_infinite_application': 'N=6661^k, k>=1, k=7 modulo8',
    'two_critical_second_site_reset_proved': False,
    'all_two_critical_valuation_three_bases_covered': False,
    'arbitrary_auxiliary_termination_proved': False,
    'new_ordinary_lychrel_construction': False,
    'paper_separate_composition_review_completed': True,
    'paper_reviewer_authored_finite_and_exceptional_packages': True,
    'independent_component_review_of_finite_and_exceptional_packages_completed': True,
    'proof_assistant_formalization_asserted': False,
}


def read(name):
    raw = (ROOT/name).read_bytes()
    return json.loads(gzip.decompress(raw) if name.endswith('.gz') else raw)


def inherited():
    assert digest(BASELINE) == BASELINE_SHA
    saved = read(BASELINE)
    assert preserve(saved) == 2300
    paths = set(saved['inherited_non_overview_files_sha256']) | set(saved['new_files_sha256'])
    assert len(paths) == 2292
    old = paths | OVERVIEWS | {BASELINE}
    assert len(old) == 2295 and old <= inventory()
    return old


def bound_reports():
    records, bindings = [], 0
    for package in PACKAGES:
        record = read(package[-1])
        sources = record['source_sha256']
        assert sources[BASELINE] == BASELINE_SHA
        for source, checksum in sources.items():
            assert digest(source) == checksum, (package[-1], source)
        if 'baseline' in record:
            assert record['baseline'] == BASELINE and record['baseline_sha256'] == BASELINE_SHA
        bindings += len(sources)
        records.append(record)
    center, center_review, encounter, encounter_review, finite, finite_review, exception, exception_check, exception_review, graph, graph_review, paper = records
    assert center_review['status'] == 'fourth_entry_center_filter_independently_reviewed'
    assert center_review['terminal_gate_and_language_equivalence_mathematically_reviewed'] is True
    assert center_review['base_224691_fourth_predecessor_extinction_assumed'] is False
    assert center_review['arbitrary_local_tuple_root_reachability_asserted'] is False
    assert encounter['status'] == 'two_critical_valuation_three_encounter_exact_margins_verified'
    assert encounter['summary']['late_phase_residue_cases'] == 32
    assert encounter['complete_coset_sufficient_condition'] == SCOPE['two_critical_sufficient_condition']
    assert encounter['second_site_reset_asserted'] is False
    assert encounter_review['status'] == 'independent_two_critical_valuation_three_encounter_review_passed'
    assert encounter_review['unresolved_mathematical_gaps'] == []
    assert len(encounter_review['independent_late_modular_controls']) == 32
    assert len(encounter_review['independent_folding_controls']) == 36
    assert encounter_review['principal_interval_character_retained'] is True
    assert encounter_review['actual_root_distinguished_from_complementary_landmark'] is True
    assert finite['status'] == 'complete_adaptive_finite_band_products_reconstructed'
    assert finite['qualifying_stopping_root_parameters'] == [112345]
    assert [c['residue'] for c in finite['cases']] == list(range(1, 256, 8))
    assert sum(len(c['layers']) for c in finite['cases']) == 1402
    assert sum(r['state_domain_records'] for c in finite['cases'] for r in c['layers']) == 12723312
    assert all(c['layers'][-1]['affine_states'] == 0 for c in finite['cases'])
    assert finite_review['status'] == 'finite_valuation_three_remainder_independently_reconstructed'
    assert finite_review['blocking_findings'] == []
    assert finite_review['certificate_sha256'] == digest(PACKAGES[4][-1])
    assert finite_review['finite_parameter_count'] == 98301
    assert finite_review['complete_affine_residue_cases'] == 32
    assert finite_review['compared_complete_layers'] == 1402
    assert finite_review['compared_state_domain_records'] == 12723312
    assert finite_review['compared_stopping_root_stacks'] == 6872
    assert finite_review['compared_later_critical_stops'] == 2
    assert finite_review['latest_empty_unstopped_boundary'] == 58
    assert finite_review['frozen_fraction_column_differential_controls'] == 4096
    assert len(finite_review['mutation_controls_rejected']) == 8
    assert finite_review['producer_imported'] is False
    assert exception['status'] == 'complete_fourth_predecessor_witness_and_empty_fifth_predecessor'
    assert exception['pair_count'] == 74154 and exception['critical_index'] == 74133
    assert exception['fourth_product']['state_counts'][-1] == 448
    assert exception['fifth_product']['state_counts'][-1] == 0
    assert exception['fifth_product']['terminal_relative_boundary'] == 7
    assert exception_check['status'] == 'exceptional_depth_products_and_complete_root_witness_independently_verified'
    assert exception_check['certificate_sha256'] == digest(PACKAGES[6][-1])
    assert exception_check['compared_complete_layers'] == 36
    assert exception_check['compared_complete_stacks'] == 29248
    assert exception_check['explicit_witness']['explicit_raw_row_columns_checked'] == 296616
    assert len(exception_check['mutation_controls_rejected']) == 5
    assert exception_check['actual_finite_Q_chain_asserted'] is False
    assert exception_check['finite_center_closure_asserted'] is False
    assert exception_review['blocking_findings'] == []
    assert graph['status'] == 'conditional_center_graph_exact_controls_verified'
    control = graph['complete_base147_center_graph']
    assert (control['vertices'], control['horizon'], control['survive_horizon'], control['edges']) == (73, 84, 48, [])
    assert graph['complete_base147_raw_P1_fourth_predecessor_control']['first_empty_absolute_boundary'] == 17
    assert graph_review['status'] == 'conditional_center_return_reduction_independently_reviewed'
    assert graph_review['cycle_implication_and_all_width_bounds_mathematically_reviewed'] is True
    assert graph_review['base224691_D4_hypotheses_assumed'] is False
    assert graph_review['all_bases_graph_acyclicity_asserted'] is False
    assert paper['status'] == 'five_row_paper_mathematical_composition_review_passed'
    assert paper['paper'] == PAPER and paper['paper_sha256'] == digest(PAPER)
    assert paper['blocking_mathematical_findings'] == []
    assert paper['mathematical_corrections_required'] is False
    assert paper['reviewer_authored_finite_and_exceptional_packages'] is True
    assert paper['independent_authorship_review_of_all_underlying_packages'] is False
    assert paper['independent_finite_reconstruction']['status'] == 'saved_endpoint_reconstruction_passed_and_bound'
    assert paper['independent_finite_reconstruction']['report_sha256'] == digest(PACKAGES[5][-1])
    return bindings


def expected():
    old = inherited()
    source_count = bound_reports()
    current = inventory()-{MANIFEST}
    additions = current-old
    planned = {name for package in PACKAGES for name in package} | {PAPER, AUDIT, CHECKER}
    assert additions == planned, ('inventory delta', additions ^ planned)
    check_text(additions | OVERVIEWS)
    subprocess.run(['git', 'diff', '--check'], cwd=ROOT, check=True)
    return {'status': 'valuation_three_five_row_center_and_encounter_checkpoint_verified',
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_direct_bindings': 2300,
        'preserved_unique_non_overview_paths': 2292,
        'preserved_total_baseline_inventory': 2295,
        'scope': SCOPE,
        'inherited_baseline_tests': 1254, 'inherited_previous_delta_tests': [28, 21, 14, 7],
        'inherited_test_suites_rerun': False,
        'historical_or_new_symbolic_products_rerun_during_integration': False,
        'validation_source_bindings_checked': source_count,
        'new_certificates_or_reports': len(PACKAGES),
        'review_roles': {
            'finite_band': 'Separate researcher reconstructed every complete layer and reviewed coverage/stopping.',
            'exceptional_depth': 'Author wrote separate-equation reconstruction; separate researcher reviewed it and rechecked every witness column.',
            'center_filter': 'Separate residual-coordinate proof, literal arithmetic and terminal-language review.',
            'center_return': 'Separate proof review and complete finite raw/graph reconstruction.',
            'two_critical_encounter': 'Independent root mathematical review with exact rational/modular controls.',
            'new_paper': 'Separate composition review by finite/exceptional package author; overlapping authorship disclosed.'},
        'validation_reports_sha256': {p[-1]: digest(p[-1]) for p in PACKAGES},
        'paper': PAPER, 'paper_sha256': digest(PAPER),
        'integration_audit': AUDIT, 'integration_audit_sha256': digest(AUDIT),
        'inventory_size_excluding_this_manifest': len(current),
        'new_files': sorted(additions),
        'inherited_non_overview_files_sha256': {p: digest(p) for p in sorted(old-OVERVIEWS)},
        'new_files_sha256': {p: digest(p) for p in sorted(additions)},
        'overview_documents_sha256': {p: digest(p) for p in sorted(OVERVIEWS)},
        'english_text_local_links_python_json_and_whitespace_checked': True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    data = expected()
    if args.write:
        data['verified_at_utc'] = datetime.now(timezone.utc).isoformat()
        (ROOT/MANIFEST).write_text(json.dumps(data, indent=2)+'\n')
    else:
        saved = read(MANIFEST)
        datetime.fromisoformat(saved.pop('verified_at_utc'))
        assert saved == data, 'checkpoint differs in sources, inventory, or scope'
    print(json.dumps({'status': data['status'], 'manifest': MANIFEST,
        'manifest_sha256': digest(MANIFEST), 'new_non_manifest_files': len(data['new_files']),
        'new_source_bindings_checked': data['validation_source_bindings_checked'],
        'preserved_bindings': 2300, 'current_preservable_bindings': preserve(read(MANIFEST))}))


if __name__ == '__main__':
    main()
