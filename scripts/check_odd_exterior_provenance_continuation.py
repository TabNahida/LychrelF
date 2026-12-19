"""Preserve the arithmetic checkpoint and bind exterior-provenance evidence.

No full trajectory, symbolic product, or historical test suite is replayed
by this integration checker. --write saves the new frozen manifest.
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

BASELINE = 'results/odd_center_arithmetic_continuation_verification.json'
BASELINE_SHA = '7142bda84e5462298ab1ab9368d3ca73341e57965d7b260dcb416606f8887892'
MANIFEST = 'results/odd_exterior_provenance_continuation_verification.json'
PAPER = 'docs/odd-exterior-provenance-research-continuation.md'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
REPORTS = (
    'results/guarded_radial_dynamics_review.json',
    'results/odd_kernel_head_provenance.json',
    'results/odd_center_return_higher_modulus_obstructions.json',
    'results/valthree_prefix_dynamics_exploration.json',
    'results/odd_exterior_continuation_review.json',
)
ADDITIONS = {
    PAPER, MANIFEST,
    'docs/guarded-radial-dynamics-review.md',
    'docs/guarded-radial-dynamics.md',
    'docs/odd-center-return-higher-modulus-obstructions.md',
    'docs/odd-kernel-head-provenance.md',
    'docs/valthree-prefix-dynamics-exploration.md',
    'lychrelf/guarded_radial_dynamics.py',
    'results/valthree_prefix_horizon_samples.txt',
    'results/valthree_prefix_screen_records.txt',
    'scripts/check_odd_exterior_provenance_continuation.py',
    'scripts/explore_valthree_prefix_dynamics.py',
    'scripts/explore_valthree_prefix_screen.cpp',
    'scripts/review_guarded_radial_dynamics.py',
    'scripts/review_odd_exterior_continuation.py',
    'scripts/verify_odd_center_return_higher_modulus_obstructions.py',
    'scripts/verify_odd_kernel_head_provenance.py',
    'tests/test_guarded_radial_dynamics.py',
} | set(REPORTS)


def read(path):
    return json.loads((ROOT/path).read_text())


def check_evidence():
    payloads = [read(path) for path in REPORTS]
    for path, data in zip(REPORTS, payloads):
        for key in ('source_sha256', 'sources'):
            bindings = data.get(key, {})
            if isinstance(bindings,dict):
                for name, expected in bindings.items():
                    assert digest(name) == expected, (path,name)
    guarded, heads, modulus, prefixes, review = payloads
    assert guarded['status'] == 'independent_mathematical_source_and_integer_controls_passed'
    assert guarded['one_step']['distinct_constructed_retained_words'] == 151896
    assert guarded['multiple_steps']['constructed_temporal_cones'] == 48148
    assert guarded['multiple_steps']['fully_certified_cones'] == 6152
    assert guarded['unknown_claimed_undefined'] is False
    assert guarded['guards_claimed_necessary'] is False
    assert heads['source_sha256'] == digest('scripts/verify_odd_kernel_head_provenance.py')
    assert heads['status'] == 'exact_head_provenance_and_early_kernel_classification_checked'
    assert heads['word_controls']['words'] == 11148
    assert not heads['general_exterior_exclusion_asserted']
    assert not heads['general_return_graph_acyclicity_asserted']
    assert modulus['status'] == 'passed'
    assert modulus['parity_recurrence']['defined_inputs'] == 13790
    assert modulus['shell_and_D4_equivalence']['D4_target_pairs'] == 132345
    assert not modulus['universal_K3_five_pair_mismatch_decided']
    assert not modulus['new_graph_acyclicity_asserted']
    assert prefixes['time_uniform_four_pair_bound_disproved'] is True
    assert prefixes['original_horizon_conjecture_resolved'] is False
    assert prefixes['independent_integer_reconstruction_count'] == 4
    assert not prefixes['ordinary_lychrel_construction_asserted']
    assert review['status'] == 'independent_startup_and_counterexample_reconstruction_passed'
    assert review['startup']['complete_small_kernel_states'] == 8480
    assert review['generic_quotient_obstructions'] == {
        'higher_modulus_pairs':48, 'same_window_and_full_residue_pairs':32}
    assert len(review['frozen_actual_stationary_shells']) == 7
    assert [r['seed'] for r in review['temporal_counterexamples']] == [120345653,78809717]
    assert all(r['all_240_maps_defined'] for r in review['temporal_counterexamples'])
    assert review['complete_exploratory_sample_replayed'] is False


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    assert digest(BASELINE) == BASELINE_SHA
    prior = read(BASELINE)
    assert preserve(prior) == 2398
    old = (set(prior['inherited_non_overview_files_sha256']) |
           set(prior['new_files_sha256']) | OVERVIEWS | {BASELINE})
    expected = old | ADDITIONS
    actual = inventory() | {MANIFEST}
    assert expected == actual, {'missing':sorted(expected-actual),'extra':sorted(actual-expected)}
    check_evidence()
    check_text((ADDITIONS-{MANIFEST}) | OVERVIEWS)
    result = {
        'status':'odd_exterior_provenance_continuation_verified',
        'baseline':BASELINE,'baseline_sha256':BASELINE_SHA,
        'preserved_non_overview_direct_bindings':2398,
        'paper':PAPER,'paper_sha256':digest(PAPER),
        'new_reports_sha256':{p:digest(p) for p in REPORTS},
        'inherited_non_overview_files_sha256':{p:digest(p) for p in sorted(old-OVERVIEWS)},
        'new_files_sha256':{p:digest(p) for p in sorted(ADDITIONS-{MANIFEST})},
        'overview_documents_sha256':{p:digest(p) for p in sorted(OVERVIEWS)},
        'new_files':sorted(ADDITIONS-{MANIFEST}),
        'scope':{
            'guarded_local_rule_all_integer_bases_at_least_two':True,
            'one_lookahead_pair_per_certified_step':True,
            'unknown_guard_means_undefined':False,
            'K3_K4_startup_classification_unbounded_in_parameters':True,
            'startup_exclusion_extended_to_return_horizon':False,
            'time_uniform_four_pair_bound_disproved':True,
            'horizon_specific_five_pair_question_resolved':False,
            'b_squared_minus_one_gives_additional_D4_targets_excluded':False,
            'generic_fixed_window_plus_width_plus_full_residue_quotient_refuted':True,
            'new_universal_graph_acyclicity_proved':False,
            'arbitrary_Q_termination_proved':False,
            'new_ordinary_Lychrel_construction':False,
            'broader_research_goal_remains_active':True,
        },
        'review_roles':{
            'guarded_rule':'Formula author, implementation author, and independent reviewer are distinct.',
            'startup':'Separate formula author; root proof audit and older-engine reconstructions.',
            'higher_modulus':'Guarded-rule reviewer authored this package; root audits proof and reconstructs counterexamples.',
            'exploration':'Separate C++ author with four integer cross-checks; root additionally reconstructs both temporal counterexamples.',
        },
        'new_guarded_unit_tests_passed_in_authoring_session':6,
        'inherited_arithmetic_sieve_unit_tests':6,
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
        saved.pop('verified_at_utc',None)
        assert saved == result, 'the frozen continuation manifest no longer matches'
    print(json.dumps({'status':result['status'],'preserved_bindings':2398,
                      'new_files_excluding_manifest':len(ADDITIONS)-1}))


if __name__ == '__main__':
    main()
