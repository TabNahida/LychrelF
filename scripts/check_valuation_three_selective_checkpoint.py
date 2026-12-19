"""Bind selective valuation-three extinction, memory, and coupled obstructions.

Verify saved evidence without replaying historical suites or new producers.
Do not conflate separate equations with independent mathematical authorship.
"""
from datetime import datetime, timezone
from pathlib import Path
import argparse
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.check_scalar_pulse_checkpoint import check_text, digest, inventory
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/higher_valuation_checkpoint_verification.json'
BASELINE_SHA = '75d9c9640863a8f67698bb08850a07855022e2c99a33ef1bc613dc810dc3a6e7'
MANIFEST = 'results/valuation_three_selective_checkpoint_verification.json'
PAPER = 'docs/odd-valuation-three-selective-research-continuation.md'
AUDIT = 'docs/odd-valuation-three-selective-integration-audit.md'
CHECKER = 'scripts/check_valuation_three_selective_checkpoint.py'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
PACKAGES = (
    ('docs/odd-valuation-three-mantissa-extinction.md',
     'scripts/certify_odd_valuation_three_mantissa_extinction.py',
     'results/odd_valuation_three_mantissa_extinction_certificate.json',
     'scripts/validate_odd_valuation_three_mantissa_extinction.py',
     'results/odd_valuation_three_mantissa_extinction_validation.json'),
    ('docs/odd-valuation-three-exceptional-memory.md',
     'scripts/validate_odd_valuation_three_exceptional_memory.py',
     'results/odd_valuation_three_exceptional_memory.json'),
    ('docs/odd-valuation-three-exceptional-memory-review.md',
     'scripts/review_odd_valuation_three_exceptional_memory.py',
     'results/odd_valuation_three_exceptional_memory_review.json'),
    ('docs/odd-valuation-three-terminal-row-obstruction.md',
     'scripts/verify_odd_valuation_three_terminal_row_obstruction.py',
     'results/odd_valuation_three_terminal_row_obstruction.json'),
)
REPORT_HASHES = {
    'results/odd_valuation_three_mantissa_extinction_certificate.json': '88d159f37a927ac424c46b88bd9ebba4014ac9b0b2f61ee5209f063b0d4d6852',
    'results/odd_valuation_three_mantissa_extinction_validation.json': 'd5ae91af27af7d625639e19dc1737b5bb3c35cf91933366bd951dedfbdfc79f9',
    'results/odd_valuation_three_exceptional_memory.json': '40dbe01633d72313b54db448030a7fe47d78ad8d7d5c877e812af791b99ffe50',
    'results/odd_valuation_three_exceptional_memory_review.json': 'a0bf77149424cb108c7017130d50d817bf552fe2df076ff274c3bb40e5fc5943',
    'results/odd_valuation_three_terminal_row_obstruction.json': '84a99d12139d847a41dc5fb69a34cda35bb9b3f9967c5d7220961f589202f021',
}
SCOPE = {
    'goal': 'Continue odd-base Lychrel research; the goal remains active.',
    'selected_family': 'N=7021*2401^k, k>=0; one critical A and valuation three.',
    'exact_selection': '179*N<=1024*(3*4^t)<=181*N for an integer t>=0.',
    'infinitely_many_selected_exponents': 'Written irrational-rotation proof, not finite extrapolation.',
    'selected_P1_double_predecessor_extinction': 'By relative phase2t+6, before the first root return.',
    'selected_minimum_initial_retained_width': '2L, L=696*7^(4k)',
    'selected_all_width_growth_bound': 'n>=2L+(2L-3)*(d-1)',
    'selected_conditional_first_entry_maps': 3,
    'selected_loss_and_recovery_and_compatible_positive_growth_cycles_excluded': True,
    'all_family_members_claimed_selected': False,
    'selected_family_composition_separate_end_to_end_review_recorded': False,
    'mantissa_raw_reconstruction_has_separate_equations_same_author': True,
    'signed_memory_correction': '|Z_j|<=floor((j-2)/3)',
    'total_memory_bound': '|s_j|<=2j-3+4*floor((j-2)/3)',
    'sublinear_exceptional_correction': 'Uniform O(n^(2/3)) on an interior nonrepeating critical unit segment n<L.',
    'sublinear_formal_memory_proved': False,
    'exceptional_memory_separate_mathematical_review_passed': True,
    'universal_P1_double_and_triple_extinction': 'Refuted by the frozen actual base3507 witness.',
    'base3507_fourth_row_capacity_gaps': [124, 563],
    'fixed_depth_four_window_from_reset_superset': 'Refuted by m=256u+217, u>=22, surviving through relative boundary11.',
    'new_local_four_row_path_full_root_reachability_proved': False,
    'universal_full_root_fourth_predecessor_extinction_resolved': False,
    'arbitrary_auxiliary_termination_proved': False,
    'ordinary': 'No new ordinary Lychrel construction follows; earlier constructions remain valid.',
}


def read(name):
    return json.loads((ROOT/name).read_text())


def inherited():
    assert digest(BASELINE) == BASELINE_SHA
    data = read(BASELINE)
    assert preserve(data) == 2269
    bound = set(data['inherited_non_overview_files_sha256']) | set(data['new_files_sha256'])
    assert len(bound) == 2255
    old = bound | OVERVIEWS | {BASELINE}
    assert len(old) == 2258 and old <= inventory()
    return old


def check_reports():
    reports, counts = [], []
    for name, expected in REPORT_HASHES.items():
        assert digest(name) == expected, name
        data = read(name)
        assert data['baseline'] == BASELINE and data['baseline_sha256'] == BASELINE_SHA
        sources = data['source_sha256']
        assert BASELINE in sources
        for path, value in sources.items():
            assert digest(path) == value, (name, path)
        counts.append(len(sources))
        reports.append(data)
    assert counts == [15, 14, 15, 18, 12]
    authored, reconstructed, memory, review, terminal = reports
    assert authored['status'] == 'exact_selection_margins_and_normalized_tail_controls_passed'
    assert reconstructed['status'] == 'mantissa_selection_and_complete_two_row_controls_reconstructed'
    assert reconstructed['certificate_sha256'] == digest(PACKAGES[0][2])
    assert authored['selected_exponents'] == reconstructed['selected_exponents']
    assert [r['k'] for r in authored['selected_exponents']] == [167, 276, 398, 507, 616, 738, 847, 969]
    assert authored['summary'] == {'complete_tail_controls': 4, 'normalized_tail_columns': 15188,
                                   'maximum_N_bits': 5707, 'maximum_normalized_frontier': 4}
    assert reconstructed['summary'] == {'complete_tail_controls': 4, 'normalized_frontiers_compared': 15192,
        'raw_row_columns': 30376, 'maximum_raw_stack_frontier': 16,
        'selection_parameters': 1001, 'selected_parameters': 8, 'mutation_rejections': 4}
    for a, r in zip(authored['controls'], reconstructed['controls']):
        assert a['layers'] == r['layers']
        assert a['exact_first_empty_phase'] == r['exact_first_empty_phase'] == a['extinction_bound']
        assert r['layers'][-1]['count'] == r['raw_stack_layer_counts'][-1] == 0
    assert authored['all_family_members_claimed_selected'] is False
    assert authored['all_valuation_three_P1_double_extinction_asserted'] is False
    assert reconstructed['separate_mathematical_review_asserted_by_this_script'] is False

    assert memory['status'] == 'valuation_three_exceptional_memory_exact_identities_verified'
    assert review['status'] == 'independent_mathematical_review_passed'
    assert review['unresolved_mathematical_gaps'] == []
    assert memory['summary'] == review['author_saved_control_counts'] == {
        'affine_prefix_layers': 3, 'affine_prefix_raw_rows': 16, 'affine_prefix_edges': 24,
        'potential_inequalities': 16, 'centered_recurrence_identities': 96,
        'unit_congruence_controls': 20, 'complete_return_negative_controls': 5}
    assert review['independent_affine_prefix_audit']['raw_rows_by_layer'] == [4, 4, 8]
    assert review['independent_affine_prefix_audit']['direct_input_edges'] == 24
    assert review['independent_affine_prefix_audit']['shared_package_prefix_solver_used'] is False
    assert memory['formal_memory_sublinear_bound_asserted'] is False
    assert memory['universal_P1_double_or_triple_extinction_asserted'] is False
    assert memory['frozen_obstruction']['complete_triple_predecessor_of_P1_exists'] is True
    assert len(memory['signed_potential_inequalities']) == 16
    assert len(memory['centered_recurrence_identities']) == 96

    assert terminal['status'] == 'valuation_three_root_survivors_and_fourth_row_obstructions_verified'
    root = terminal['root_survivor']
    assert root['complete_root_predecessor_depth'] == 3
    assert root['affected_literal_raw_columns_verified'] == 54
    assert root['one_row_extinction_before_first_root_refuted'] is True
    assert root['triple_predecessor_extinction_before_first_root_refuted'] is True
    fourth = terminal['base3507_fourth_row_terminal_gap']
    assert fourth['frozen_complete_frontier_raw_stacks'] == 128
    assert [r['strict_output_gap'] for r in fourth['branches']] == [124, 563]
    for row in fourth['branches']:
        assert row['smallest_offered_output']-row['largest_fourth_output_capacity'] == row['strict_output_gap'] > 0
    survivor = terminal['unbounded_four_row_local_survivor']
    assert len(survivor['verified_affine_raw_edges']) == 56
    assert len(survivor['stationary_reference_columns']) == 14
    assert survivor['survivor_through_relative_boundary'] == 11
    assert survivor['initial_state_in_complete_reset_superset'] is True
    assert survivor['root_reachability_of_incoming_stack_asserted'] is False
    assert survivor['full_word_predecessor_survival_asserted'] is False
    assert terminal['uniform_fourth_predecessor_extinction_refuted_by_this_package'] is False
    return sum(counts)


def expected():
    old = inherited()
    source_count = check_reports()
    names = inventory()-{MANIFEST}
    additions = names-old
    planned = {p for package in PACKAGES for p in package} | {PAPER, AUDIT, CHECKER}
    assert additions == planned, ('unexpected inventory delta', additions ^ planned)
    assert len(additions) == 17 and len(names) == 2275
    check_text(additions | OVERVIEWS)
    subprocess.run(['git', 'diff', '--check'], cwd=ROOT, check=True)
    return {'status': 'valuation_three_selective_extinction_memory_and_obstructions_checkpoint_verified',
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_direct_bindings': 2269,
        'preserved_unique_non_overview_paths': 2255, 'scope': SCOPE,
        'inherited_baseline_tests': 1254, 'inherited_previous_delta_tests': [28, 21, 14, 7],
        'inherited_suites_rerun': False, 'new_unittest_modules': [],
        'new_certificates_or_reports': 5, 'validation_source_bindings_checked': source_count,
        'independent_mathematical_reviews': ['exceptional-memory theorem'],
        'new_composition_and_paper_independent_review_recorded': False,
        'raw_replays_or_producers_rerun_at_integration': False,
        'proof_assistant_formalization_asserted': False,
        'validation_reports_sha256': {p: digest(p) for p in REPORT_HASHES},
        'paper': PAPER, 'paper_sha256': digest(PAPER),
        'integration_audit': AUDIT, 'integration_audit_sha256': digest(AUDIT),
        'inventory_size_excluding_this_manifest': len(names), 'new_files': sorted(additions),
        'inherited_non_overview_files_sha256': {p: digest(p) for p in sorted(old-OVERVIEWS)},
        'new_files_sha256': {p: digest(p) for p in sorted(additions)},
        'overview_documents_sha256': {p: digest(p) for p in sorted(OVERVIEWS)},
        'english_text_and_local_links_checked': True, 'git_diff_check_passed': True}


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
        assert saved == data, 'checkpoint differs in sources, scope, or inventory'
    print(json.dumps({'status': data['status'], 'manifest': MANIFEST,
                      'manifest_sha256': digest(MANIFEST), 'new_files': len(data['new_files']),
                      'validation_source_bindings': data['validation_source_bindings_checked'],
                      'preserved_bindings': 2269}))


if __name__ == '__main__':
    main()
