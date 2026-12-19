"""Bind the uniform four-row theorem and non-antipodal memory continuation.

Read saved complete reconstructions; do not replay historical producers.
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

BASELINE = 'results/valuation_three_selective_checkpoint_verification.json'
BASELINE_SHA = 'cfaaf0cdcba8379a0cb61c042daca461ca140caa9c01930fa8e00b751b83a94f'
MANIFEST = 'results/valuation_three_uniform_checkpoint_verification.json'
PAPER = 'docs/odd-valuation-three-uniform-research-continuation.md'
AUDIT = 'docs/odd-valuation-three-uniform-integration-audit.md'
CHECKER = 'scripts/check_valuation_three_uniform_checkpoint.py'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
PACKAGES = (
    ('docs/odd-valuation-three-mantissa-composition-review.md',
     'scripts/review_odd_valuation_three_mantissa_composition.py',
     'results/odd_valuation_three_mantissa_composition_review.json'),
    ('docs/odd-valuation-three-four-row-cutoff.md',
     'scripts/certify_odd_valuation_three_four_row_cutoff.py',
     'results/odd_valuation_three_four_row_cutoff_certificate.json.gz'),
    ('docs/odd-valuation-three-four-row-cutoff-review.md',
     'scripts/validate_odd_valuation_three_four_row_cutoff.py',
     'results/odd_valuation_three_four_row_cutoff_validation.json'),
    ('docs/odd-valuation-three-formal-memory.md',
     'scripts/validate_odd_valuation_three_formal_memory.py',
     'results/odd_valuation_three_formal_memory.json'),
    ('docs/odd-valuation-three-formal-memory-completion-review.md',
     'scripts/review_odd_valuation_three_formal_memory_completion.py',
     'results/odd_valuation_three_formal_memory_completion_review.json'),
)
SCOPE = {
    'goal': 'Continue odd-base Lychrel research; goal remains active.',
    'four_row_base_scope': 'Stationary-positive, one critical site, v2(b+5)=3, b>=1572867.',
    'four_row_parameter_scope': 'm=256u+r, r=1,9,...,249, every integer u>=3072.',
    'unrestricted_P1_fourth_predecessor_empty': True,
    'first_empty_relative_boundary_from_reset_superset': 19,
    'terminal_pending_gap_lower_bound': 19,
    'unrestricted_five_edge_chain_penultimate_S': True,
    'conditional_first_entry_from_width_at_least_2L': 4,
    'loss_then_recovery_excluded': True,
    'width_2L_minus_1_possible_first_entry_horizons': [4],
    'width_2L_minus_1_entry_penultimate': 'P1',
    'general_minimum_initial_width_proved': False,
    'general_all_width_growth_coefficient_proved': False,
    'all_family_members_k_ge_1_covered': 'N=7021*2401^k; conditional bound four.',
    'earlier_selected_family_stronger_theorem_preserved': True,
    'earlier_mantissa_composition_independent_review_completed': True,
    'formal_memory_scope': 'First-site nu3 usable interior segment, every prior legal history, n=j-2<L.',
    'formal_memory_bound': '8sqrt(N)(1+ln N)(2+ln N)+3',
    'total_memory_budget': 'N>=2^36 implies |s_j|<(N-105)/36',
    'antipodality_required_for_formal_memory': False,
    'fatal_window_encounter_proved_by_memory_alone': False,
    'balanced_family_full_formal_cycle': 'N=7021*2401^k',
    'balanced_family_claimed_antipodal': False,
    'arbitrary_auxiliary_termination_proved': False,
    'new_ordinary_lychrel_construction': False,
    'new_paper_separate_end_to_end_mathematical_review_asserted': False,
}


def read(name):
    payload = (ROOT/name).read_bytes()
    return json.loads(gzip.decompress(payload) if name.endswith('.gz') else payload)


def inherited():
    assert digest(BASELINE) == BASELINE_SHA
    data = read(BASELINE)
    assert preserve(data) == 2281
    paths = set(data['inherited_non_overview_files_sha256']) | set(data['new_files_sha256'])
    assert len(paths) == 2273
    old = paths | OVERVIEWS | {BASELINE}
    assert len(old) == 2276 and old <= inventory()
    return old


def reports():
    data, bindings = [], 0
    for package in PACKAGES:
        report = read(package[-1])
        assert report['baseline'] == BASELINE and report['baseline_sha256'] == BASELINE_SHA
        for name, value in report['source_sha256'].items():
            assert digest(name) == value, (package[-1], name)
        bindings += len(report['source_sha256'])
        data.append(report)
    composition, cutoff, reconstructed, memory, completion = data[:5]
    assert composition['status'] == 'independent_mantissa_infinitude_to_growth_and_paper_review_passed'
    assert composition['independent_end_to_end_composition_review'] is True
    assert composition['blocking_findings'] == [] and composition['source_corrections_required'] is False
    assert all(v == 'passed' for v in composition['mathematical_composition_review'].values())
    assert sum(c['saved_frontiers'] for c in composition['saved_controls_audit']['saved_control_stream_comparisons']) == 15192
    assert cutoff['status'] == 'complete_unbounded_four_row_products_empty_at_relative_boundary19'
    assert cutoff['summary'] == {'unbounded_residue_cases': 32, 'inverse_rows': 4,
        'columns_per_case': 22, 'layers_per_case': 23, 'state_domain_records': 238592}
    assert [c['residue'] for c in cutoff['cases']] == list(range(1, 256, 8))
    for case in cutoff['cases']:
        assert case['parameter_domain'] == [3072, None]
        assert len(case['layers']) == 23 and not case['layers'][-1]
        assert all(case['layers'][:-1]) and len(case['layers'][-2]) == 192
        assert case['first_empty_relative_boundary'] == 19
    assert reconstructed['status'] == 'valuation_three_four_row_cutoff_independently_verified'
    assert reconstructed['blocking_findings'] == []
    assert reconstructed['certificate_sha256'] == digest(PACKAGES[1][-1])
    assert reconstructed['complete_affine_residue_cases'] == 32
    assert reconstructed['compared_complete_layers'] == 736
    assert reconstructed['compared_state_domain_records'] == 238592
    assert reconstructed['stationary_reference_raw_columns'] == 704
    assert reconstructed['terminal_minimum_pending_gap_over_all_parameters'] == 19
    assert len(reconstructed['mutation_controls_rejected']) == 7
    assert reconstructed['width_2L_minus_1_possible_first_entry_horizons'] == [4]
    assert reconstructed['width_2L_minus_1_penultimate_word_if_entry'] == 'P1'
    assert reconstructed['new_producer_imported'] is False
    assert reconstructed['exact_minimum_initial_width_asserted'] is False
    assert reconstructed['all_width_growth_bound_asserted'] is False
    assert memory['status'] == 'valuation_three_formal_memory_exact_controls_verified'
    assert memory['summary'] == {'quarter_classes': 4, 'exact_base_coset_residues': 348,
        'selected_prime_power_order_controls': 4, 'saved_terminal_boundaries': 14}
    assert memory['exact_rational_cutoff']['threshold'] == 2**36
    assert memory['exact_rational_cutoff']['strict_margin_at_threshold'] == '121361770248241/600300'
    for key in ('antipodality_required', 'general_coset_zero_mean_assumed',
                'global_P1_extinction_asserted', 'ordinary_lychrel_construction_asserted'):
        assert memory[key] is False
    assert completion['status'] == 'independent_formal_memory_mathematical_review_passed'
    assert completion['unresolved_mathematical_gaps'] == []
    assert completion['independent_crt_balance']['odd_residues'] == 174
    assert completion['independent_crt_balance']['even_residues'] == 174
    assert completion['independent_cutoff']['margin_at_2pow36'] == '121361770248241/600300'
    assert completion['odd_root_control']['formal_memory'] == -13
    return bindings


def expected():
    old = inherited()
    count = reports()
    current = inventory()-{MANIFEST}
    additions = current-old
    planned = {name for package in PACKAGES for name in package} | {PAPER, AUDIT, CHECKER}
    assert additions == planned, ('unexpected inventory delta', additions ^ planned)
    check_text(additions | OVERVIEWS)
    subprocess.run(['git', 'diff', '--check'], cwd=ROOT, check=True)
    return {'status': 'valuation_three_uniform_cutoff_and_formal_memory_checkpoint_verified',
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_direct_bindings': 2281,
        'preserved_unique_non_overview_paths': 2273, 'scope': SCOPE,
        'inherited_baseline_tests': 1254, 'inherited_previous_delta_tests': [28, 21, 14, 7],
        'inherited_test_suites_rerun': False,
        'historical_producers_or_new_symbolic_products_rerun_during_integration': False,
        'validation_source_bindings_checked': count,
        'new_certificates_or_reports': len(PACKAGES),
        'independent_review_scopes': ['Earlier mantissa composition and paper',
            'New complete affine cutoff, temporal bound and finite-center limitation',
            'New non-antipodal formal-memory completion'],
        'new_paper_separate_end_to_end_review_recorded': False,
        'proof_assistant_formalization_asserted': False,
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
        'manifest_sha256': digest(MANIFEST), 'new_files': len(data['new_files']),
        'validation_source_bindings': data['validation_source_bindings_checked'],
        'preserved_bindings': 2281}))


if __name__ == '__main__':
    main()
