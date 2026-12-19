"""Preserve the five-row baseline and bind the new finite-center completion.

Integration reads saved evidence and checks scope; it does not repeat products.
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

BASELINE = 'results/valuation_three_five_row_checkpoint_verification.json'
BASELINE_SHA = 'cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439'
MANIFEST = 'results/valuation_three_center_completion_checkpoint_verification.json'
PAPER = 'docs/odd-valuation-three-center-completion-research-continuation.md'
AUDIT = 'docs/odd-valuation-three-center-completion-integration-audit.md'
CHECKER = 'scripts/check_valuation_three_center_completion_checkpoint.py'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
PACKAGES = (('docs/odd-valuation-three-exceptional-fourth-entry.md',
  'scripts/certify_odd_valuation_three_exceptional_fourth_entry.py',
  'results/odd_valuation_three_exceptional_fourth_entry_certificate.json.gz'),
 ('scripts/validate_odd_valuation_three_exceptional_fourth_entry.py',
  'results/odd_valuation_three_exceptional_fourth_entry_validation.json'),
 ('docs/odd-valuation-three-exceptional-fourth-entry-review.md',
  'scripts/review_odd_valuation_three_exceptional_fourth_entry.py',
  'results/odd_valuation_three_exceptional_fourth_entry_review.json'),
 ('docs/odd-valuation-three-exceptional-horizon-five-centers.md',
  'scripts/certify_odd_valuation_three_exceptional_horizon_five_centers.py',
  'results/odd_valuation_three_exceptional_horizon_five_centers.json'),
 ('docs/odd-valuation-three-exceptional-horizon-five-centers-review.md',
  'scripts/review_odd_valuation_three_exceptional_horizon_five_centers.py',
  'results/odd_valuation_three_exceptional_horizon_five_centers_review.json'),
 ('docs/odd-valuation-three-actual-fifth-entry.md',
  'scripts/certify_odd_valuation_three_actual_fifth_entry.py',
  'results/odd_valuation_three_actual_fifth_entry_certificate.json'),
 ('scripts/validate_odd_valuation_three_actual_fifth_entry.py',
  'results/odd_valuation_three_actual_fifth_entry_validation.json'),
 ('docs/odd-valuation-three-actual-fifth-entry-review.md',
  'scripts/review_odd_valuation_three_actual_fifth_entry.py',
  'results/odd_valuation_three_actual_fifth_entry_review.json'),
 ('docs/odd-valuation-three-five-step-center-graph.md',
  'scripts/verify_odd_valuation_three_five_step_center_graph.py',
  'results/odd_valuation_three_five_step_center_graph.json'),
 ('docs/odd-valuation-three-exceptional-growth-completion.md',
  'scripts/verify_odd_valuation_three_exceptional_growth_completion.py',
  'results/odd_valuation_three_exceptional_growth_completion.json'))
EXTRA_REVIEW_PACKAGES = (
    ('docs/odd-valuation-three-five-step-center-graph-review.md',
     'scripts/review_odd_valuation_three_five_step_center_graph.py',
     'results/odd_valuation_three_five_step_center_graph_review.json'),
    ('docs/odd-valuation-three-center-completion-review.md',
     'scripts/review_odd_valuation_three_center_completion.py',
     'results/odd_valuation_three_center_completion_review.json'),
)
SCOPE = {
    'goal': 'Continue odd-base Lychrel research; goal remains active.',
    'exceptional_base': 224691,
    'stationary_pair_count': 74154,
    'short_boundary_width': 148307,
    'short_boundary_excluded_first_entry_horizons': [4, 5],
    'short_boundary_ever_entry_language_empty': True,
    'exact_minimum_initial_entry_width': 148308,
    'minimum_attained_at_time_zero': True,
    'actual_five_map_first_entry_constructed': True,
    'actual_fifth_entry_source_width': 148308,
    'conditional_first_entry_bound_sharp_for_actual_Q': 5,
    'loss_then_recovery_excluded': True,
    'all_width_depth_decrement': 148303,
    'all_width_depth_bound': 'depth>=d>=1 => n>=148308+148303*(d-1)',
    'inequality_attained_at_every_depth_asserted': False,
    'exceptional_compatible_positive_S_block_growth_cycles_excluded': True,
    'general_D5_local_four_digit_family': 'K4(W)=2W(b+1)^2+(2-delta)*b^2+3+delta; odd W in 1..2m-3; delta=[W>m].',
    'general_D5_local_family_scope': 'odd m>=3; no full-root reachability implied.',
    'conditional_mixed_width_center_graph_vertices': '2m-1',
    'conditional_graph_edge_duration': '2L+target_width-source_width',
    'conditional_graph_cycle_duration': '2L times edge count',
    'conditional_graph_cycle_equivalent_to_unbounded_S_depth': True,
    'general_graph_acyclicity_proved': False,
    'exceptional_graph_empty_by_short_boundary_proof': True,
    'exceptional_graph_enumerated': False,
    'arbitrary_auxiliary_termination_proved': False,
    'new_ordinary_lychrel_construction': False,
    'proof_assistant_formalization_asserted': False,
}


def read(name):
    raw = (ROOT/name).read_bytes()
    return json.loads(gzip.decompress(raw) if name.endswith('.gz') else raw)


def inherited():
    assert digest(BASELINE) == BASELINE_SHA
    saved = read(BASELINE)
    assert preserve(saved) == 2346
    paths = set(saved['inherited_non_overview_files_sha256']) | set(saved['new_files_sha256'])
    assert len(paths) == 2331
    old = paths | OVERVIEWS | {BASELINE}
    assert len(old) == 2334 and old <= inventory()
    return old


def bound_reports():
    packages = PACKAGES+EXTRA_REVIEW_PACKAGES
    assert len(packages) == 12, 'Both separate composition and mixed-graph reviews are required.'
    records, bindings = [], 0
    for package in packages:
        report = read(package[-1])
        sources = report['source_sha256']
        assert sources[BASELINE] == BASELINE_SHA
        for name, checksum in sources.items():
            assert digest(name) == checksum, (package[-1],name)
        bindings += len(sources)
        assert report.get('blocking_findings',[]) == []
        records.append(report)
    h4,h4check,h4review,h5,h5review,actual,actualcheck,actualreview,graph,growth = records[:10]
    assert h4['status'] == 'complete_reset_superset_horizon_four_center_gate_empty'
    assert h4['source_width'] == 148307 and h4['exact_entry_horizon'] == 4
    assert h4['accepted_last_edges'] == 0 and h4['complete_last_edges'] == 928
    assert h4['product']['middle_closed_terminal_stacks'] == 96
    assert h4['global_D4_prefix_exclusion_assumed'] is False
    assert h4check['status'] == 'exceptional_horizon_four_center_obstruction_independently_reconstructed'
    assert h4check['compared_complete_layers'] == 25 and h4check['compared_complete_raw_stacks'] == 2688
    assert len(h4check['mutation_controls_rejected']) == 7
    assert h4review['status'] == 'exceptional_fourth_entry_separate_researcher_review_passed'
    assert h4review['complete_final_edges_compared'] == 928
    assert h4review['separate_researcher_from_package_author'] is True
    assert h4review['strict_digit_excess'] == 112323
    assert h5['status'] == 'short_width_horizon_five_excluded_by_exact_terminal_center_gates'
    assert h5['source_width'] == 148307 and h5['map_count'] == 5
    assert h5['width_2L_minus_1_fifth_entry_impossible'] is True
    assert h5['complete_reset_superset_terminal_count'] == 448
    assert h5review['status'] == 'exceptional_horizon_five_centers_independently_reviewed'
    assert h5review['complete_last_edges_reconstructed'] == 1152
    assert h5review['two_digit_obstruction_stacks'] == 16
    assert h5review['required_first_high_carry'] == 0 and h5review['actual_first_high_carry'] == 1
    assert h5review['finite_control_comparisons'] == 48768
    assert len(h5review['mutation_controls_rejected']) == 7
    assert actual['status'] == 'actual_five_map_first_entry_constructed_by_literal_digits'
    assert actual['initial_retained_width'] == 148308 and actual['actual_first_entry_time'] == 5
    assert actual['literal_addition_digit_columns'] == 1483100
    assert actual['complete_terminal_gate_counts'] == [448,112,32,16,2]
    assert actualcheck['status'] == 'actual_fifth_entry_full_literal_reconstruction_passed'
    assert actualcheck['distinct_implementation_same_author'] is True
    assert len(actualcheck['mutation_controls_rejected']) == 5
    assert actualreview['status'] == 'actual_fifth_entry_independent_mathematical_and_full_carry_review_passed'
    assert actualreview['independent_addition_digit_columns'] == 1483100
    assert actualreview['all_modified_witness_raw_boundary_states_compared'] == 296620
    assert actualreview['stationary_mismatch_counts'] == [25,23,23,21,2,0]
    assert actualreview['initial_source_leading_digit'] == 112344
    assert graph['status'] == 'D5_local_residual_family_and_mixed_width_return_reduction_verified'
    symbolic = graph['symbolic_local_family']
    assert len(symbolic['affine_cases']) == 40 and symbolic['proved_integer_inequalities'] == 1040
    assert sum(c['all_bit_and_source_digit_choices'] for c in graph['finite_literal_controls']) == 224632
    control = graph['new_base147_width_four_control']
    assert (control['new_width_four_vertices'],control['failures'],control['survive_both_horizons']) == (72,26,46)
    assert control['new_edges'] == [] and control['union_vertices'] == 145
    assert graph['complete_base224691_graph_evaluated'] is False
    assert graph['globally_reachable_local_tuple_claimed'] is False
    assert graph['unconditional_graph_acyclicity_claimed'] is False
    assert growth['status'] == 'exceptional_growth_composition_premises_and_arithmetic_verified'
    theorem = growth['conclusion']
    assert theorem['exact_minimum_initial_entry_width'] == 148308
    assert theorem['sharp_actual_conditional_entry_bound'] == 5
    assert theorem['all_width_depth_constant'] == 148303
    assert theorem['all_width_depth_bound'] == SCOPE['all_width_depth_bound']
    assert theorem['compatible_positive_stationary_block_cycles_excluded'] is True
    assert theorem['growth_inequality_attained_at_every_depth'] is False
    assert theorem['arbitrary_Q_termination_proved'] is False
    assert len(growth['mutation_controls_rejected']) == 7
    validate_extra_reviews(records[10:])
    return packages,bindings


def validate_extra_reviews(records):
    graph, paper = records
    assert graph['status'] == 'D5_local_center_family_and_mixed_width_graph_independently_reviewed'
    symbolic = graph['symbolic_independent_review']
    assert symbolic['affine_cases'] == 40
    assert symbolic['proved_real_affine_inequalities'] == 1040
    assert symbolic['exact_polynomial_interpolation_evaluations'] == 320
    assert graph['integer_local_controls']['total_source_choices'] == 73904
    control = graph['base147_independent_digit_reconstruction']
    assert (control['new_width_four_vertices'],control['failures'],control['survivors_without_S']) == (72,26,46)
    assert control['edges'] == [] and control['every_defined_map_checked_for_S'] is True
    assert control['elementary_digit_columns'] == 404755
    assert len(graph['rejected_mutation_controls']) == 6
    for key in ('producer_arithmetic_imported','general_graph_acyclicity_claimed',
                'large_base_graph_evaluated','arbitrary_Q_termination_claimed',
                'ordinary_lychrel_construction_claimed'):
        assert graph[key] is False
    assert paper['status'] == 'exceptional_center_completion_separate_composition_review_passed'
    assert paper['separate_researcher_from_synthesis_and_component_authors'] is True
    assert paper['source_sha256'][PAPER] == digest(PAPER)
    assert paper['source_sha256']['docs/odd-valuation-three-exceptional-growth-completion.md'] == digest(
        'docs/odd-valuation-three-exceptional-growth-completion.md')
    centers = paper['independent_complete_terminal_center_checks']
    assert centers['fourth_terminal_count'] == 320 and centers['fourth_empty_center_survivors'] == 96
    assert centers['fifth_gate_counts'] == [448,64,16,0]
    induction = paper['symbolic_width_induction']
    assert (induction['B'],induction['D'],induction['c']) == (148308,5,148303)
    assert induction['depth_indeterminate'] is True and induction['depth_sampling_used'] is False
    assert paper['full_horizon_union_reviewed'] is True
    assert paper['no_recovery_and_padding_domain_reviewed'] is True
    assert paper['time_zero_and_all_width_scope_reviewed'] is True
    assert len(paper['interface_negative_controls_rejected']) == 10
    assert paper['arbitrary_Q_termination_asserted'] is False
    assert paper['ordinary_lychrel_construction_asserted'] is False


def expected():
    old = inherited()
    packages, bindings = bound_reports()
    current = inventory()-{MANIFEST}
    additions = current-old
    planned = {name for package in packages for name in package} | {PAPER,AUDIT,CHECKER}
    assert additions == planned, ('inventory delta',additions ^ planned)
    check_text(additions | OVERVIEWS)
    subprocess.run(['git','diff','--check'],cwd=ROOT,check=True)
    return dict(status='valuation_three_center_completion_checkpoint_verified',
        baseline=BASELINE,baseline_sha256=BASELINE_SHA,
        preserved_non_overview_direct_bindings=2346,
        preserved_unique_non_overview_paths=2331,
        preserved_total_baseline_inventory=2334,
        scope=SCOPE,
        inherited_baseline_tests=1254,inherited_previous_delta_tests=[28,21,14,7],
        inherited_test_suites_rerun=False,
        historical_or_new_products_replayed_during_integration=False,
        validation_source_bindings_checked=bindings,new_certificates_or_reports=len(packages),
        review_roles={
            'horizon_four': 'Author separate-equation checker; another researcher rebuilds every new raw layer and final edge.',
            'horizon_five': 'Separate researcher compares all terminals and reconstructs all final edges; reviewer authored horizon-four and earlier prefix work.',
            'actual_fifth_entry': 'Author distinct checker plus separate researcher full literal and raw-boundary reconstruction.',
            'general_D5_graph': 'Separate researcher reviews local arithmetic, mixed-width timing and conditional graph proof.',
            'fixed_base_composition_and_paper': 'Separate researcher reviews both short horizons, actual sharpness, no recovery, exact padding and induction.'},
        validation_reports_sha256={p[-1]:digest(p[-1]) for p in packages},
        paper=PAPER,paper_sha256=digest(PAPER),
        integration_audit=AUDIT,integration_audit_sha256=digest(AUDIT),
        inventory_size_excluding_this_manifest=len(current),new_files=sorted(additions),
        inherited_non_overview_files_sha256={p:digest(p) for p in sorted(old-OVERVIEWS)},
        new_files_sha256={p:digest(p) for p in sorted(additions)},
        overview_documents_sha256={p:digest(p) for p in sorted(OVERVIEWS)},
        english_text_local_links_python_json_and_whitespace_checked=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args = parser.parse_args()
    data = expected()
    if args.write:
        data['verified_at_utc'] = datetime.now(timezone.utc).isoformat()
        (ROOT/MANIFEST).write_text(json.dumps(data,indent=2)+'\n')
    else:
        saved = read(MANIFEST)
        datetime.fromisoformat(saved.pop('verified_at_utc'))
        assert saved == data, 'checkpoint differs in evidence, inventory or scope'
    print(json.dumps(dict(status=data['status'],manifest=MANIFEST,manifest_sha256=digest(MANIFEST),
        new_non_manifest_files=len(data['new_files']),source_bindings=data['validation_source_bindings_checked'],
        preserved_bindings=2346,current_preservable_bindings=preserve(read(MANIFEST)))))


if __name__ == '__main__':
    main()
