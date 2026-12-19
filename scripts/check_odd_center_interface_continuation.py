"""Preserve the exterior checkpoint and bind exact center-interface evidence.

This integration check validates saved reports and source hashes. It does
not replay historical suites, full trajectories, or symbolic products.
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

BASELINE = 'results/odd_exterior_provenance_continuation_verification.json'
BASELINE_SHA = 'c5fff9f1f52cc099cfa2ee781a91e97bbdb2ce192caaa180c7bdfd93636dea55'
MANIFEST = 'results/odd_center_interface_continuation_verification.json'
PAPER = 'docs/odd-center-interface-research-continuation.md'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
REPORTS = (
    'results/inner_carry_summary_monoid.json',
    'results/center_carry_summary_review.json',
    'results/stationary_carry_boundary.json',
    'results/valthree_carry_summary_collisions.json',
)
ADDITIONS = {
    PAPER, MANIFEST,
    'docs/center-carry-summary.md',
    'docs/center-carry-summary-review.md',
    'docs/inner-carry-summary-monoid.md',
    'docs/valthree-carry-summary-collisions.md',
    'lychrelf/center_carry_summary.py',
    'scripts/check_odd_center_interface_continuation.py',
    'scripts/review_center_carry_summary.py',
    'scripts/verify_inner_carry_summary_monoid.py',
    'scripts/verify_stationary_carry_boundary.py',
    'scripts/verify_valthree_carry_summary_collisions.py',
    'tests/test_center_carry_summary.py',
} | set(REPORTS)


def read(path):
    return json.loads((ROOT/path).read_text())


def check_evidence():
    payloads = [read(path) for path in REPORTS]
    for path, data in zip(REPORTS, payloads):
        for key in ('sources', 'source_sha256'):
            bindings = data.get(key, {})
            if isinstance(bindings, dict):
                for name, expected in bindings.items():
                    assert digest(name) == expected, (path,name)
    monoid, review, boundary, traces = payloads
    assert monoid['source_sha256'] == digest('scripts/verify_inner_carry_summary_monoid.py')
    assert monoid['status'] == 'odd_inner_summary_spatial_monoid_exactly_classified'
    assert len(monoid['positive_even_tables']) == 11
    assert len(monoid['odd_b1mod4_tables']) == 11
    assert len(monoid['odd_b3mod4_tables']) == 13
    algebra = monoid['finite_algebra']
    assert len(algebra['normal_forms_outer_first']) == 20
    assert algebra['base3_every_transformation_has_at_most_three_pairs']
    assert all(len(basis['normal_form_images']) == 20 for basis in algebra['basis_audits'])
    quotient = monoid['ordinary_observation_quotient']
    assert quotient['minimal_states_for_this_observation'] == 3
    assert len(quotient['distinct_quotient_transformations']) == 6
    assert monoid['even_bases_classified'] is False
    assert monoid['summary_autonomous_under_Q'] is False
    controls = monoid['independent_integer_controls']
    assert controls['literal_center_words'] == 2060
    assert controls['literal_wrapped_words'] == 37548
    assert controls['numeric_vs_symbolic_actions'] == 138688
    assert controls['attainment_recipes_checked'] == 1568
    assert review['status'] == 'independent_spatial_API_review_and_temporal_obstruction_passed'
    assert review['spatial_controls']['complete_words'] == 21400
    assert review['spatial_controls']['every_cut_checks'] == 63640
    assert review['spatial_controls']['additional_large_base_long_window_cases'] == 500
    assert review['temporal_counterexample']['parameter_pairs'] == 527
    assert review['stationary_retention_iff_review']['status'] == 'written_mathematical_and_source_audit_passed'
    assert review['historical_producers_replayed'] is False
    assert boundary['status'] == 'stationary_boundary_predicate_matches_exact_exterior_and_integer_Q'
    assert boundary['base_count'] == 95
    assert boundary['all_phase_table_checks'] == 101380
    assert boundary['critical_phase_table_checks'] == 356
    assert boundary['independent_complete_integer_words'] == 500
    assert boundary['return_horizon_exclusion_proved'] is False
    assert traces['actual_Q_maps_checked'] == 482
    assert traces['all_radial_cuts_checked'] == 30246
    assert sum(traces['all_cut_phi_inventory'].values()) == 30246
    assert traces['every_cut_phi_independently_checked_by_integer_arithmetic']
    collision = [entry['record'] for entry in traces['actual_fifth_pair_birth_collision']]
    assert [(r['label'],r['time']) for r in collision] == [(225,153),(147,161)]
    assert [r['next_first_unmatched_sum'] for r in collision] == [621,441]
    for key in ('prefix_pairs','first_unmatched_sum','current_center_phi','tail_phi','raw_source','raw_target'):
        assert collision[0][key] == collision[1][key]
    assert traces['deterministic_time_closure_of_recorded_summary_disproved']
    assert traces['spatial_boundary_sufficiency_disproved'] is False
    assert traces['graph_horizon_five_pair_conjecture_resolved'] is False
    assert traces['ordinary_lychrel_construction_asserted'] is False


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    assert digest(BASELINE) == BASELINE_SHA
    prior = read(BASELINE)
    assert preserve(prior) == 2421
    old = (set(prior['inherited_non_overview_files_sha256']) |
           set(prior['new_files_sha256']) | OVERVIEWS | {BASELINE})
    expected, actual = old | ADDITIONS, inventory() | {MANIFEST}
    assert expected == actual, {'missing':sorted(expected-actual), 'extra':sorted(actual-expected)}
    check_evidence()
    check_text((ADDITIONS-{MANIFEST}) | OVERVIEWS)
    result = {
        'status':'odd_center_interface_continuation_verified',
        'baseline':BASELINE, 'baseline_sha256':BASELINE_SHA,
        'preserved_non_overview_direct_bindings':2421,
        'paper':PAPER, 'paper_sha256':digest(PAPER),
        'new_reports_sha256':{p:digest(p) for p in REPORTS},
        'inherited_non_overview_files_sha256':{p:digest(p) for p in sorted(old-OVERVIEWS)},
        'new_files_sha256':{p:digest(p) for p in sorted(ADDITIONS-{MANIFEST})},
        'overview_documents_sha256':{p:digest(p) for p in sorted(OVERVIEWS)},
        'new_files':sorted(ADDITIONS-{MANIFEST}),
        'scope':{
            'exact_spatial_interface_all_integer_bases_at_least_two':True,
            'odd_base_attainable_interface_classification_uniform':True,
            'full_interface_states_b1mod4':12,
            'full_interface_states_b3mod4':16,
            'full_spatial_transformation_monoid_size':20,
            'narrow_observation_minimal_state_count':3,
            'narrow_observation_transformation_monoid_size':6,
            'even_base_state_counts_classified':False,
            'stationary_last_pair_retention_iff_all_positive_odd_roots':True,
            'generic_fixed_window_width_center_interface_time_closure_refuted':True,
            'all_radius_counterexamples_claimed_kernel_reachable':False,
            'new_return_horizon_exclusion':False,
            'new_universal_graph_acyclicity_proved':False,
            'arbitrary_Q_termination_proved':False,
            'new_ordinary_Lychrel_construction':False,
            'broader_research_goal_remains_active':True,
        },
        'review_roles':{
            'interface':'Root implementation; separate mathematical/source review with independent whole-integer controls.',
            'classification':'Separate author; root audits symbolic threshold partition, seed partition, and uniform attainment recipes.',
            'boundary':'Root proof and phase/integer checks; separate written proof audit of carry dependence.',
            'traces':'Separate author; independently compares literal carry columns and whole-integer arithmetic.',
        },
        'new_center_interface_unit_tests_passed_in_authoring_session':6,
        'inherited_guarded_unit_tests':prior['new_guarded_unit_tests_passed_in_authoring_session'],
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
        assert saved == result, 'the frozen center-interface manifest no longer matches'
    print(json.dumps({'status':result['status'], 'preserved_bindings':2421,
                      'new_files_excluding_manifest':len(ADDITIONS)-1}))


if __name__ == '__main__':
    main()
