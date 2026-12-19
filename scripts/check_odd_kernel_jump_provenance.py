"""Preserve the temporal checkpoint and bind jump/provenance evidence.

Saved reports and source bindings are checked without replaying old suites
or any of the new full enumeration products during integration.
"""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.check_scalar_pulse_checkpoint import check_text, digest, inventory
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/odd_kernel_temporal_constraints_verification.json'
BASELINE_SHA = '13c385395f7b84eb52817c712608fd34e9ca1e8053ff0bc78284e62cfa5ff00b'
MANIFEST = 'results/odd_kernel_jump_provenance_verification.json'
PAPER = 'docs/odd-kernel-jump-provenance-continuation.md'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
REPORTS = (
    'results/short_kernel_birth_jumps.json',
    'results/stationary_block_repair_gate.json',
    'results/odd_summary_image_provenance.json',
    'results/eventual_early_kernel_events.json',
    'results/eventual_early_kernel_events_review.json',
)
ADDITIONS = {
    PAPER, MANIFEST,
    'docs/short-kernel-prefix-jumps.md',
    'docs/stationary-block-repair-gate.md',
    'docs/odd-summary-image-provenance.md',
    'docs/eventual-early-kernel-events.md',
    'docs/eventual-early-kernel-events-review.md',
    'scripts/check_odd_kernel_jump_provenance.py',
    'scripts/explore_short_kernel_birth_jumps.cpp',
    'scripts/explore_short_kernel_birth_jumps.py',
    'scripts/verify_stationary_block_repair_gate.py',
    'scripts/verify_odd_summary_image_provenance.py',
    'scripts/certify_eventual_early_kernel_events.py',
    'scripts/verify_eventual_early_kernel_events_review.py',
    'results/short_kernel_birth_jumps_small_records.txt',
} | set(REPORTS)


def read(name):
    return json.loads((ROOT/name).read_text())


def check_evidence():
    data = [read(name) for name in REPORTS]
    for name, payload in zip(REPORTS, data):
        for key in ('source_sha256', 'sources'):
            for source, expected in payload.get(key, {}).items():
                assert digest(source) == expected, (name, source)
    jumps, block, image, early, review = data
    assert jumps['source_prefix_unit_growth_for_short_kernels_disproved']
    assert jumps['short_kernel_M_minus_E_at_most_one_disproved']
    for key in ('critical_barrier_crossing_found', 'new_full_S_entry_found',
                'horizon_qualified_M_minus_E_conjecture_proved',
                'uniform_maximum_prefix_bound_asserted',
                'ordinary_lychrel_construction_asserted'):
        assert jumps[key] is False
    totals = {'complete_initial_kernel_count':727,
              'defined_source_states_observed':92460,
              'Q_addition_columns':26900107,
              'repair_gate_checks':92365, 'tail_first_carry_columns':13172219}
    for key, expected in totals.items():
        assert sum(row[key] for row in jumps['run_summaries']) == expected
    assert len(jumps['complete_results']) == 727
    assert len(jumps['growth_records']) == 1330
    assert all(row[-1] == 1 for row in jumps['growth_records'])
    multiple = jumps['multiple_pair_jump_records']
    assert [row[:4] for row in multiple] == [[5,4,1,0],[147,4,105,286],[515,3,105,263]]
    assert all(row[6]-row[4] == 2 for row in multiple)
    assert jumps['prefix_loss_size_histogram'] == {'1':1270}
    assert jumps['independent_integer_complete_trajectory_count'] == 10
    controls = jumps['independent_integer_controls']
    assert sum(row['Q_addition_columns_independently_replayed'] for row in controls) == 870893
    assert all(row['every_prefix_change_and_final_checksum_matches'] for row in controls)
    diagnostics = jumps['qualifying_horizon_diagnostics']
    assert [row['base'] for row in diagnostics] == [147,515]
    assert all(row['all_states_through_each_prescribed_later_horizon_have_M_minus_E_at_most_one'] for row in diagnostics)
    episodes = jumps['all_five_pair_episodes']
    assert sorted((r['vertex'][2],r['birth_time'],r['duration_states']) for r in episodes) == [(147,162,1),(225,154,6),(437,267,5),(437,295,1)]
    assert block['exact_finite_center_iff']
    assert block['genuine_pair_width_guard'] == 'n>=2*j'
    assert block['boundary_first_carry_required']
    assert block['boundary_second_carry_only_when_last_column_critical_and_unchanged']
    assert sum(r['complete_radial_profiles'] for r in block['complete_small_controls']) == 6471
    assert sum(r['genuine_cut_checks'] for r in block['complete_small_controls']) == 12641
    assert sum(r['integer_cases'] for r in block['targeted_critical_controls']) == 86672
    family = block['uniform_actual_image_two_pair_jump']
    assert [len(family[key]) for key in ('predecessor_affine_digits_low_first',
            'source_affine_digits_low_first','target_affine_digits_low_first')] == [7,8,9]
    assert len(family['digit_range_inequalities']) == 26
    assert image['status'] == 'passed'
    assert image['edge_counts'] == {'0':16,'1':15}
    assert len(image['exact_one_predecessor_edges']) == 31
    assert len(image['removed_edges']) == 8
    assert image['universal_affine_certificate']['witness_count'] == 31
    recipes = image['universal_affine_certificate']['records']
    assert sum(r['lower_parameter'] == 2 for r in recipes) == 1
    assert all(r['lower_parameter'] in (1,2) for r in recipes)
    ic = image['independent_integer_controls']
    assert sum(r['complete_profiles'] for r in ic['complete_profiles']) == 91375
    assert sum(r['defined_two_step_profiles'] for r in ic['complete_profiles']) == 42492
    assert sum(r['larger_image_successor_checks'] for r in ic['complete_profiles']) == 84909
    assert ic['all31_edges_observed'] and ic['selected_integer_witness_checks'] == 155
    for key in ('arbitrary_path_attainment_asserted',
                'exact_deeper_predecessor_relation_asserted',
                'universal_D4_return_exclusion_asserted'):
        assert image[key] is False
    assert early['status'] == 'eventual_early_kernel_events_certified'
    for key, expected in {'horizon':8,'modulus_period':512,'residue_classes':64,
            'candidate_trajectories_per_class':193,'symbolic_trajectories':12352,
            'linear_nonnegative_checks':2696128,'event_nonidentity_checks':89632,
            'uniform_sufficient_q':81,'uniform_sufficient_m':41473,
            'independent_integer_trajectory_controls':37056}.items():
        assert early[key] == expected, key
    assert early['all_labels_covered_by_sparse_candidate_theorem']
    assert all(r['two_reference_pair_acquisitions'] == 0 for r in early['rows'])
    count_table = early['event_counts_by_m_mod64']
    assert [count_table[str(r)]['failure_counts_by_first_map'] for r in range(1,64,8)] == [
        {'2':1,'7':n} for n in (3,2,4,2,3,2,2,2)]
    assert [count_table[str(r)]['head_counts_by_first_time'].get('8',0) for r in range(1,64,8)] == [6,0,1,0,0,0,1,0]
    for key in ('bounded_exception_region_classified', 'stationary_root_existence_assumed',
                'full_return_horizon_exclusion_proved', 'ordinary_Lychrel_existence_asserted'):
        assert early[key] is False
    assert review['status'] == 'passed'
    assert review['producer_imported_or_run'] is False
    assert review['finite_probe_used_as_unbounded_proof'] is False
    assert review['totals'] == {
        'symbolic_trajectories':12352, 'linear_inequalities':2696128,
        'event_nonidentities':89632, 'divisions':1298656,
        'integer_limit_negative_remainders':435544,
        'negative_slope_event_comparisons':88384,
    }
    assert review['per_candidate_integer_boundary_controls'] == 12352
    assert review['all_saved_trace_hashes_match']
    assert review['all_saved_candidate_thresholds_match']
    assert review['period_512_odd_label_formulas_verified']
    assert review['period_64_count_table_all_eight_lifts_checked'] == count_table
    assert review['complete_all_label_control_count'] == 332008
    assert review['complete_outside_candidate_control_count'] == 330464
    assert review['uniform_sufficient_q'] == 81
    assert review['uniform_sufficient_m'] == 41473
    assert review['uniform_threshold_optimality_asserted'] is False
    assert review['all_label_unbounded_coverage_relies_on_imported_sparse_label_theorem']
    assert review['bounded_exception_region_classified'] is False
    assert review['stationary_root_existence_assumed'] is False
    assert review['full_return_horizon_exclusion_proved'] is False


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    assert digest(BASELINE) == BASELINE_SHA
    prior = read(BASELINE)
    assert preserve(prior) == 2457
    old = (set(prior['inherited_non_overview_files_sha256']) |
           set(prior['new_files_sha256']) | OVERVIEWS | {BASELINE})
    expected, actual = old | ADDITIONS, inventory() | {MANIFEST}
    assert expected == actual, {'missing':sorted(expected-actual), 'extra':sorted(actual-expected)}
    check_evidence()
    check_text((ADDITIONS-{MANIFEST}) | OVERVIEWS)
    result = {
        'status':'odd_kernel_jump_provenance_verified',
        'baseline':BASELINE, 'baseline_sha256':BASELINE_SHA,
        'preserved_non_overview_direct_bindings':2457,
        'paper':PAPER, 'paper_sha256':digest(PAPER),
        'new_reports_sha256':{p:digest(p) for p in REPORTS},
        'inherited_non_overview_files_sha256':{p:digest(p) for p in sorted(old-OVERVIEWS)},
        'new_files_sha256':{p:digest(p) for p in sorted(ADDITIONS-{MANIFEST})},
        'overview_documents_sha256':{p:digest(p) for p in sorted(OVERVIEWS)},
        'new_files':sorted(ADDITIONS-{MANIFEST}),
        'scope':{
            'actual_short_kernel_unit_growth_and_modular_gap_one_disproved':True,
            'counterexamples_occur_before_prescribed_return_horizons':False,
            'critical_cut_crossing_found':False,
            'exact_actual_finite_center_stationary_block_gate':True,
            'genuine_source_pair_width_guard_retained':True,
            'uniform_actual_image_widths_7_8_9_two_pair_jump':True,
            'uniform_jump_family_claimed_short_kernel_reachable':False,
            'exact_one_predecessor_summary_edge_count':31,
            'twice_iterated_power_collapse_summary_excluded':True,
            'deeper_edge_or_arbitrary_path_attainment_claimed':False,
            'eventual_periodicity_for_each_fixed_early_horizon_proved':True,
            'complete_unbounded_H8_m1mod8_tail_classification':True,
            'new_return_horizon_exclusion':False,
            'arbitrary_Q_termination_proved':False,
            'new_ordinary_Lychrel_construction':False,
            'broader_research_goal_remains_active':True,
        },
        'review_roles':{
            'short_kernel_jumps':'Separate author compares C++ digit engine with ten complete integer ancestries; root audits both engines and all growth-record guards.',
            'block_gate':'Separate author; root audits inherited local necessity, finite-tail carry closure, critical neighbor rules, and central-pair exception.',
            'image_provenance':'Separate author; both root and theory agent independently audit indexed carry exclusions, center case, and extreme-digit endpoint.',
            'eventual_early_events':'Root proof and affine implementation; one separate mathematical proof audit and another author independently reconstructs all candidate labels, carry certificates, and event-root thresholds.',
        },
        'new_unit_test_suite_added':False,
        'new_mathematical_certificates_and_independent_controls_passed':True,
        'inherited_early_label_unit_tests':prior['new_early_label_unit_tests_passed_in_authoring_session'],
        'inherited_center_interface_unit_tests':prior['inherited_center_interface_unit_tests'],
        'inherited_guarded_unit_tests':prior['inherited_guarded_unit_tests'],
        'inherited_arithmetic_sieve_unit_tests':prior['inherited_arithmetic_sieve_unit_tests'],
        'inherited_baseline_tests':prior['inherited_baseline_tests'],
        'inherited_previous_delta_tests':prior['inherited_previous_delta_tests'],
        'inherited_test_suites_rerun':False,
        'full_products_or_tests_replayed_during_integration':False,
        'english_text_local_links_python_json_and_whitespace_checked':True,
    }
    if args.write:
        result['verified_at_utc'] = datetime.now(timezone.utc).isoformat()
        (ROOT/MANIFEST).write_text(json.dumps(result,indent=2)+'\n')
    else:
        saved = read(MANIFEST)
        saved.pop('verified_at_utc', None)
        assert saved == result, 'the frozen jump/provenance manifest no longer matches'
    print(json.dumps({'status':result['status'], 'preserved_bindings':2457,
                      'new_files_excluding_manifest':len(ADDITIONS)-1}))


if __name__ == '__main__':
    main()
