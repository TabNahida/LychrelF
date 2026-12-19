"""Bind temporal-constraint evidence while preserving the center checkpoint.

This checks saved evidence, scope, text, and hashes. It does not replay
historical suites or the new producers' complete enumeration products.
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

BASELINE = 'results/odd_center_interface_continuation_verification.json'
BASELINE_SHA = '5ec182c08145ea690de44ce1ad052123220d7b9bfab4fef828f5afb79281fe69'
MANIFEST = 'results/odd_kernel_temporal_constraints_verification.json'
PAPER = 'docs/odd-kernel-temporal-constraints-continuation.md'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
REPORTS = (
    'results/odd_summary_successor_language.json',
    'results/odd_summary_successor_language_review.json',
    'results/stationary_defect_repair_gate.json',
    'results/odd_kernel_early_labels_review.json',
    'results/odd_kernel_early_label_screens.json',
)
ADDITIONS = {
    PAPER, MANIFEST,
    'docs/odd-summary-successor-language.md',
    'docs/odd-summary-successor-language-review.md',
    'docs/stationary-defect-repair-gate.md',
    'docs/odd-kernel-early-labels-review.md',
    'lychrelf/odd_kernel_early_labels.py',
    'tests/test_odd_kernel_early_labels.py',
    'scripts/check_odd_kernel_temporal_constraints.py',
    'scripts/verify_odd_summary_successor_language.py',
    'scripts/review_odd_summary_successor_language.py',
    'scripts/verify_stationary_defect_repair_gate.py',
    'scripts/review_odd_kernel_early_labels.py',
    'scripts/certify_odd_kernel_early_labels.py',
} | set(REPORTS)


def read(name):
    return json.loads((ROOT/name).read_text())


def check_evidence():
    payloads = [read(name) for name in REPORTS]
    for name, data in zip(REPORTS, payloads):
        for key in ('sources', 'source_sha256'):
            for source, expected in data.get(key, {}).items():
                assert digest(source) == expected, (name, source)
    successor, successor_review, gate, labels_review, screens = payloads
    assert successor['edge_counts_by_source_width_parity'] == {'0':20, '1':24}
    assert {p:len(v) for p,v in successor['image_tables_by_width_parity'].items()} == {'0':7, '1':6}
    graph = successor['induced_post_image_graph']
    assert (graph['vertices'], graph['total_edges']) == (13, 39)
    assert graph['edge_counts_by_current_width_parity'] == {'0':19, '1':20}
    assert graph['terminal_labels'] == ['100100', '111100']
    affine = successor['unbounded_affine_attainment_certificate']
    assert affine['witness_count'] == len(affine['witnesses']) == 44
    assert len(affine['distinct_digit_range_inequalities']) == 54
    controls = successor['independent_integer_controls']
    assert controls['complete_profile_total'] == 91375
    assert controls['independent_affine_witness_checks'] == 308
    assert controls['all_44_edges_observed_at_base_19']
    assert successor_review['status'] == 'passed'
    assert successor_review['producer_finite_upper_components'] == 3
    assert successor_review['producer_unbounded_affine_witnesses'] == 44
    assert successor_review['source_parity_edge_counts'] == {'0':20, '1':24}
    assert successor_review['independent_complete_profiles']['complete_radial_profiles'] == 2128
    assert successor_review['independent_recipes']['integer_witness_checks'] == 220
    for key in ('producer_large_profile_product_replayed',
                'image_source_predecessor_attainment_asserted',
                'path_attainment_asserted', 'universal_D4_return_exclusion_asserted'):
        assert successor_review[key] is False
    assert gate['theorem_scope'] == 'all stationary-positive odd bases; all finite retained tails'
    assert gate['first_defect_required'] is True
    for key in ('second_carry_condition_needed_at_repair',
                'source_or_second_neutral_repair_possible',
                'finite_checks_used_as_unbounded_proof',
                'short_kernel_horizon_nonentry_proved',
                'ordinary_lychrel_existence_asserted'):
        assert gate[key] is False
    counts = {
        'formal_six_bit_cases':8969984, 'attainable_cases':2239200,
        'spatial_cross_checks':43644, 'independent_integer_controls':1464,
        'independent_odd_center_barrier_controls':774,
        'odd_center_barrier_retained_prefixes':196,
    }
    for key, expected in counts.items():
        assert sum(row[key] for row in gate['controls']) == expected, key
    assert [row['base'] for row in gate['controls']] == [5,9,13,19,49,51,147,515]
    assert [row['attainable_repairs'] for row in gate['controls']] == [42,24,31,23,34,266,327,953]
    assert all(row['neutral_repairs'] == 0 for row in gate['controls'])
    traces = gate['frozen_trace_checks']
    assert traces['source_records_checked'] == 482
    assert traces['guarded_defect_doubling_checks'] == 472
    assert len(traces['prefix_growth_events']) == 12
    jump = gate['actual_Q_image_barrier_jump']
    assert jump['retained_widths'] == [241,242,243]
    assert jump['matching_prefix_lengths'] == [0,12,120]
    assert jump['actual_Q_image_jump'] == 108
    assert jump['forbidden_repair_cut'] == 14
    assert jump['short_K3_or_K4_reachability_asserted'] is False
    assert jump['generic_Q_image_unit_growth_bound_disproved']
    assert labels_review['status'] == 'passed'
    assert labels_review['candidate_sets']['exact_set_comparisons'] == 3168
    small = labels_review['complete_small_kernels']
    assert small['kernels'] == 16641 and small['defined_maps'] == 195380
    assert small['first_failure_events'] == 713 and small['head_occurrences'] == 2787
    assert small['positive_head_sentinel'] == {'m':17, 'label':3, 'step':2, 'head':32}
    assert labels_review['fixed_residue']['fixed_label_traces'] == 345
    assert labels_review['fixed_residue']['stationary_root_existence_assumed'] is False
    assert labels_review['universal_return_cycle_exclusion_asserted'] is False
    assert screens['status'] == 'complete_sparse_early_event_screens_certified'
    rows = screens['rows']
    assert len(rows) == 14 and all(row['horizon'] == 12 for row in rows)
    assert sum(row['distinct_labels_evaluated'] for row in rows) == 22550
    assert sum(row['literal_map_attempts'] for row in rows) == 270162
    assert all(row['all_other_labels_have_neither_event'] for row in rows)
    for row in rows:
        m = int(row['m'])
        assert row['failure_candidates'] == min(m,1536)
        assert row['head_candidates'] == min(m,3072)
        assert row['distinct_labels_evaluated'] == min(m,3073)
        assert int(row['certified_surviving_labels']) == m-len(row['exact_early_failures'])
        assert int(row['certified_labels_without_head_acquisition']) == m-len(row['exact_early_head_acquisitions'])
    assert [int(row['m']) for row in rows[-3:]] == [8*10**30+i for i in (1,9,17)]
    assert [len(row['exact_early_failures']) for row in rows[-3:]] == [26,5,12]
    assert [len(row['exact_early_head_acquisitions']) for row in rows[-3:]] == [90,5,4]
    assert screens['candidate_theorem_required']
    for key in ('candidate_membership_claimed_sufficient',
                'omitted_labels_randomly_sampled',
                'stationary_root_existence_checked_for_large_bases',
                'return_horizons_checked', 'arbitrary_Q_termination_asserted'):
        assert screens[key] is False


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    assert digest(BASELINE) == BASELINE_SHA
    prior = read(BASELINE)
    assert preserve(prior) == 2437
    old = (set(prior['inherited_non_overview_files_sha256']) |
           set(prior['new_files_sha256']) | OVERVIEWS | {BASELINE})
    expected, actual = old | ADDITIONS, inventory() | {MANIFEST}
    assert expected == actual, {'missing':sorted(expected-actual), 'extra':sorted(actual-expected)}
    check_evidence()
    check_text((ADDITIONS-{MANIFEST}) | OVERVIEWS)
    result = {
        'status':'odd_kernel_temporal_constraints_verified',
        'baseline':BASELINE, 'baseline_sha256':BASELINE_SHA,
        'preserved_non_overview_direct_bindings':2437,
        'paper':PAPER, 'paper_sha256':digest(PAPER),
        'new_reports_sha256':{p:digest(p) for p in REPORTS},
        'inherited_non_overview_files_sha256':{p:digest(p) for p in sorted(old-OVERVIEWS)},
        'new_files_sha256':{p:digest(p) for p in sorted(ADDITIONS-{MANIFEST})},
        'overview_documents_sha256':{p:digest(p) for p in sorted(OVERVIEWS)},
        'new_files':sorted(ADDITIONS-{MANIFEST}),
        'scope':{
            'arbitrary_source_successor_relation_exact_all_b16t3_t_positive':True,
            'image_alphabet_sizes_even_odd':[7,6],
            'successor_edge_counts_even_odd':[20,24],
            'induced_graph_vertices_edges':[13,39],
            'induced_graph_edgewise_image_prehistory_or_paths_claimed':False,
            'first_defect_repair_iff_all_stationary_positive_odd_bases':True,
            'critical_cut_growth_barrier_includes_exhausted_centers':True,
            'actual_Q_image_prefix_jump_witness':108,
            'jump_witness_short_kernel_reachability_or_unbounded_jumps_claimed':False,
            'sparse_early_event_filter_all_odd_m_at_least_three':True,
            'complete_H12_screens_including_large_parameters':True,
            'fixed_arithmetic_label_safe_prefix_grows_with_modulus':True,
            'new_return_horizon_exclusion':False,
            'arbitrary_Q_termination_proved':False,
            'new_ordinary_Lychrel_construction':False,
            'broader_research_goal_remains_active':True,
        },
        'review_roles':{
            'successor_language':'Separate author and reviewer; universal proof audit, symbolic certificates, and separate integer controls.',
            'repair_gate':'Separate author; root audits retention, pending-digit correction, neutral cases, sufficiency, and center boundary.',
            'early_labels':'Root head-filter derivation and implementation; separate reviewer sharpens initial-noise bound and checks complete small kernels.',
            'large_screens':'Root producer uses old whole-integer Q; positive head sentinel fixes an initial list-versus-tuple comparison error.',
        },
        'new_early_label_unit_tests_passed_in_authoring_session':5,
        'inherited_center_interface_unit_tests':prior['new_center_interface_unit_tests_passed_in_authoring_session'],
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
        assert saved == result, 'the frozen temporal-constraints manifest no longer matches'
    print(json.dumps({'status':result['status'], 'preserved_bindings':2437,
                      'new_files_excluding_manifest':len(ADDITIONS)-1}))


if __name__ == '__main__':
    main()
