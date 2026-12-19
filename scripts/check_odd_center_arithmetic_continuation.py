"""Bind the new center-arithmetic evidence and preserve the frozen baseline.

This is an integration check, not a replay of carry products or trajectories.
Use --write once to save a new manifest; otherwise verify the frozen manifest.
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

BASELINE = 'results/valuation_three_center_completion_checkpoint_verification.json'
BASELINE_SHA = '65e46c0aec1f029c9108fb8c64a6cbf6899dd3a3606302e0c00c6145d7edbb92'
MANIFEST = 'results/odd_center_arithmetic_continuation_verification.json'
PAPER = 'docs/odd-center-arithmetic-research-continuation.md'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
REPORTS = (
    'results/odd_center_return_arithmetic_review.json',
    'results/odd_center_return_sieve.json',
    'results/valthree_mixed_center_census.json',
    'results/odd_valuation_three_six_map_kernel_filter.json',
    'results/odd_valuation_three_six_map_kernel_filter_review.json',
)
ADDITIONS = {
    PAPER, MANIFEST,
    'docs/odd-center-return-arithmetic-review.md',
    'docs/odd-center-return-arithmetic.md',
    'docs/odd-valuation-three-six-map-kernel-filter.md',
    'docs/odd-valuation-three-six-map-kernel-filter-review.md',
    'docs/valthree-mixed-center-census.md',
    'lychrelf/odd_center_return_sieve.py',
    'results/valthree_mixed_center_census_records.txt',
    'scripts/certify_odd_center_return_sieve.py',
    'scripts/check_odd_center_arithmetic_continuation.py',
    'scripts/explore_valthree_mixed_center_census.cpp',
    'scripts/explore_valthree_mixed_center_census.py',
    'scripts/review_odd_center_return_arithmetic.py',
    'scripts/verify_odd_valuation_three_six_map_kernel_filter.py',
    'scripts/review_odd_valuation_three_six_map_kernel_filter.py',
    'tests/test_odd_center_return_sieve.py',
} | set(REPORTS)


def read(path):
    return json.loads((ROOT/path).read_text())


def check_evidence():
    payloads = [read(path) for path in REPORTS]
    for path, data in zip(REPORTS, payloads):
        for key in ('source_sha256', 'sources'):
            source_map = data.get(key, {})
            if isinstance(source_map, dict):
                for name, expected in source_map.items():
                    assert digest(name) == expected, (path, name)
    arithmetic, cuts, census, six, six_review = payloads
    assert arithmetic['status'] == 'passed'
    assert arithmetic['implementation_checks']['implementation_passed'] is True
    assert cuts['total_reconstructed_witnesses'] == 115
    assert cuts['total_literal_addition_columns'] == 1776044
    assert cuts['every_selected_nonedge_recomputed'] is True
    assert [r['base'] for r in cuts['bases']] == [147, 2291, 3507]
    assert all(r['acyclic'] and not r['empty_graph_inferred_from_selected_witnesses']
               for r in cuts['bases'])
    assert census['total_vertices'] == 14311 and census['total_edges'] == 0
    assert census['total_addition_columns'] == 15600866886
    assert census['integer_reconstruction_count'] == 69
    assert [r['base'] for r in census['bases']] == [147, 515, 2211, 2291, 2691, 2963, 3507]
    assert not census['universal_graph_emptiness_asserted']
    assert not census['arbitrary_auxiliary_termination_asserted']
    assert not census['ordinary_lychrel_construction_asserted']
    assert six['source_sha256'] == digest('scripts/verify_odd_valuation_three_six_map_kernel_filter.py')
    assert six['status'] == 'unbounded_six_map_kernel_failure_classification'
    assert len(six['symbolic']['sixth_map_failure_pairs']) == 19
    assert six['independent_integer_controls']['complete_kernels'] == 66176
    assert six['independent_integer_controls']['large_m_selected_kernels'] == 1158
    assert not six['general_return_graph_acyclicity_asserted']
    assert six_review['status'] == 'bounded_independent_source_and_failure_cell_review_passed'
    assert six_review['full_symbolic_product_replayed'] is False
    assert six_review['reviewed_failure_domains'] == 34
    assert six_review['bounded_failure_domains_recomputed'] == 33
    assert six_review['sixth_map_integer_points'] == 19
    return payloads


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    assert digest(BASELINE) == BASELINE_SHA
    prior = read(BASELINE)
    assert preserve(prior) == 2384
    prior_paths = set(prior['inherited_non_overview_files_sha256']) | set(prior['new_files_sha256'])
    old = prior_paths | OVERVIEWS | {BASELINE}
    expected = old | ADDITIONS
    actual = inventory() | {MANIFEST}
    assert actual == expected, {'missing':sorted(expected-actual), 'extra':sorted(actual-expected)}
    check_evidence()
    check_text((ADDITIONS-{MANIFEST}) | OVERVIEWS)
    result = {
        'status':'odd_center_arithmetic_continuation_verified',
        'baseline':BASELINE, 'baseline_sha256':BASELINE_SHA,
        'preserved_non_overview_direct_bindings':2384,
        'paper':PAPER, 'paper_sha256':digest(PAPER),
        'new_reports_sha256':{name:digest(name) for name in REPORTS},
        'inherited_non_overview_files_sha256':{name:digest(name) for name in sorted(old-OVERVIEWS)},
        'new_files_sha256':{name:digest(name) for name in sorted(ADDITIONS-{MANIFEST})},
        'overview_documents_sha256':{name:digest(name) for name in sorted(OVERVIEWS)},
        'new_files':sorted(ADDITIONS-{MANIFEST}),
        'scope':{
            'D4_necessary_affine_permutation_proved':True,
            'D5_fiber_cuts_required':True,
            'complete_bounded_graph_vertices':14311,
            'complete_bounded_graph_edges':0,
            'independently_reconstructed_cut_witnesses':115,
            'six_map_filter_large_m_removes_exactly_one_vertex':True,
            'universal_graph_acyclicity_proved':False,
            'arbitrary_Q_termination_proved':False,
            'new_ordinary_Lychrel_construction':False,
            'broader_research_goal_remains_active':True,
        },
        'review_roles':{
            'arithmetic':'Separate researcher mathematical review and independent finite algorithms.',
            'census':'Separate researcher full digit enumeration; same author selected integer checks.',
            'selected_cuts':'Root integer reconstruction using earlier Q engine; all selected witnesses replayed.',
            'six_map':'Separate symbolic author; another researcher audits source, failures and finite controls.',
        },
        'unit_test_scope':'Six targeted tests passed in the authoring session; integration does not rerun them.',
        'inherited_baseline_tests':prior['inherited_baseline_tests'],
        'inherited_previous_delta_tests':prior['inherited_previous_delta_tests'],
        'inherited_test_suites_rerun':False,
        'full_products_replayed_during_integration':False,
        'english_text_local_links_python_json_and_whitespace_checked':True,
    }
    if args.write:
        result['verified_at_utc'] = datetime.now(timezone.utc).isoformat()
        (ROOT/MANIFEST).write_text(json.dumps(result,indent=2)+'\n')
    else:
        saved = read(MANIFEST)
        saved.pop('verified_at_utc',None)
        assert saved == result, 'the frozen continuation manifest no longer matches'
    print(json.dumps({'status':result['status'], 'preserved_bindings':2384,
                      'new_files_excluding_manifest':len(ADDITIONS)-1}))


if __name__ == '__main__':
    main()
