"""Verify the higher-valuation proof checkpoint without replaying producers.

Preserve the complete valuation-two baseline, bind exact new evidence and
independent reviews, and distinguish local results from global extinction.
"""
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
import argparse
import gzip
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.check_scalar_pulse_checkpoint import check_text, digest, inventory
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/complete_pulse_checkpoint_verification.json'
BASELINE_SHA = '25aca0abeb31ec09960bd6fbce0030bcc8f7b2dc361d99b606bebe0c3c4adba5'
MANIFEST = 'results/higher_valuation_checkpoint_verification.json'
PAPER = 'docs/odd-higher-valuation-research-continuation.md'
PAPER_REVIEW = 'docs/odd-higher-valuation-paper-review.md'
ARITHMETIC_REVIEW = 'docs/odd-higher-valuation-arithmetic-pulse-obstructions-review.md'
AUDIT = 'docs/odd-higher-valuation-integration-audit.md'
CHECKER = 'scripts/check_higher_valuation_checkpoint.py'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
PACKAGES = (
    ('docs/odd-valuation-three-local-windows.md',
     'scripts/certify_odd_valuation_three_local_windows.py',
     'scripts/validate_odd_valuation_three_local_windows.py',
     'results/odd_valuation_three_local_windows_certificate.json.gz',
     'results/odd_valuation_three_local_windows_validation.json'),
    ('docs/odd-valuation-three-memory-window.md',
     'scripts/validate_odd_valuation_three_memory_window.py',
     'results/odd_valuation_three_memory_window_validation.json'),
    ('docs/odd-valuation-three-local-memory-mathematical-review.md',
     'scripts/review_odd_valuation_three_local_memory.py',
     'results/odd_valuation_three_local_memory_mathematical_review.json'),
    ('docs/odd-higher-valuation-short-entry.md',
     'scripts/certify_odd_higher_valuation_short_entry.py',
     'results/odd_higher_valuation_short_entry_certificate.json.gz'),
    ('docs/odd-higher-valuation-short-entry-review.md',
     'scripts/validate_odd_higher_valuation_short_entry.py',
     'results/odd_higher_valuation_short_entry_validation.json'),
    ('docs/odd-higher-valuation-arithmetic-pulse-obstructions.md',
     'scripts/validate_odd_higher_valuation_arithmetic_pulse_obstructions.py',
     'results/odd_higher_valuation_arithmetic_pulse_obstructions.json'),
    (ARITHMETIC_REVIEW,),
)
REPORT_HASHES = {
    'results/odd_valuation_three_local_windows_certificate.json.gz': '4046bc10cbeee83ed8c0374e5647b8962a9b1c36a939cd5ba88a13c764b2d6cf',
    'results/odd_valuation_three_local_windows_validation.json': 'af9f1ca53ea8640de8104b059be30da81ef9b8a8242117980b389cb501ad42d3',
    'results/odd_valuation_three_memory_window_validation.json': '4ade10acd901007dee04180c650e540beb9e27fd69d59b68d655a07e0f17c056',
    'results/odd_valuation_three_local_memory_mathematical_review.json': 'f58e556cd8f3a03356ff896bcede94b887fae7a346d567ba8455c399e8ea7059',
    'results/odd_higher_valuation_short_entry_certificate.json.gz': '62c83d110e22bfae01d935c0ede01cbe7cb6eeecceead1e61d2b5c237bcbf3a8',
    'results/odd_higher_valuation_short_entry_validation.json': '307bcc01134314182fd8142150157a68cb3b4a0f4a1feec9657e829d72053992',
    'results/odd_higher_valuation_arithmetic_pulse_obstructions.json': '41bacfd885c35efde5854a4a0e3ceb60321c2a1671f7a97f64283f736ca2403a',
}
SCOPE = {
    'goal': 'Continue odd-base proof research; the research goal remains active.',
    'uniform_local_class': 'Stationary-positive odd b>=51, v2(b+5)=3, first critical site.',
    'uniform_local_exclusions': 'Pre^2(P_first,2)=empty by i+5; Pre^3(P_first,3)=empty by i+3.',
    'two_site_scope': 'Every second interval length 0..3; spacing at least eight prevents interference.',
    'P1_reduction': 'Exact first inner-row deletion on the usable interior tail; coupled middle row retained.',
    'all_history_memory': '|s_j|<=6j-11, including every earlier legal boundary history.',
    'parity_free_window': '(11m+S+8)/16<=r<=(23m-S-12)/32, m>=9S+24; A/C and complements.',
    'inevitable_usable_window_encounter_proved': False,
    'uniform_valuation_three_P1_extinction_proved': False,
    'new_arithmetic_family': 'N=7^a*17^e*59^c, a,e,c>=1, a+c even; exactly one critical A.',
    'family_period': '696*7^(a-1)*17^(e-1)*59^(c-1)',
    'valuation_three_family': 'a odd; c=7-2a-4e modulo eight.',
    'family_bounded_memory_repair': 'A/C extension strip only; S<=80; local lift/output and size hypotheses required.',
    'membership_exclusion_obstruction': 's=-81, numerator337; not a reachable pulse assertion.',
    'family_temporal_fourth_entry_theorem_proved': False,
    'base3507_minimum_initial_retained_width': 1391,
    'base3507_stationary_pair_count': 696,
    'base3507_conditional_first_entry_bound_all_widths': 4,
    'base3507_all_width_growth': 'S-depth>=d>=1 implies n>=1391+1388(d-1).',
    'base3507_loss_and_recovery_excluded': True,
    'base3507_compatible_positive_stationary_block_growth_cycles_excluded': True,
    'general_boundary_criterion': 'Complete union of actual entry horizons; width induction requires positive stripping coefficient.',
    'arbitrary_auxiliary_termination_proved': False,
    'ordinary': 'No new ordinary Lychrel construction follows; earlier constructions remain valid.',
}


def read_json(name):
    raw = (ROOT/name).read_bytes()
    return json.loads(gzip.decompress(raw) if name.endswith('.gz') else raw)


def inherited():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = read_json(BASELINE)
    assert preserve(baseline) == 2242
    bound = set(baseline['inherited_non_overview_files_sha256']) | set(baseline['new_files_sha256'])
    assert len(bound) == 2229
    old = bound | OVERVIEWS | {BASELINE}
    assert len(old) == 2232 and old <= inventory()
    return old


def nonnegative_certificates(rows, key):
    for row in rows:
        values = [Fraction(v) for v in row[key]]
        assert len(values) == 3 and all(v >= 0 for v in values)
        if row['strict']:
            assert values[-1] > 0


def check_reports():
    reports, binding_counts = [], []
    for name, expected_hash in REPORT_HASHES.items():
        assert digest(name) == expected_hash, name
        data = read_json(name)
        sources = data.get('source_sha256', data.get('source_bindings'))
        assert sources
        assert BASELINE in sources or name == PACKAGES[2][-1]
        for path, expected in sources.items():
            assert digest(path) == expected, (name, path)
        binding_counts.append(len(sources))
        reports.append(data)
    assert binding_counts == [11, 13, 9, 11, 13, 17, 7]
    local, local_review, memory, math_review, short, short_review, arithmetic = reports
    assert local['schema'] == 'odd-valuation-three-local-windows-v1'
    assert local_review['status'] == 'valuation_three_local_windows_exact_reconstruction_passed'
    assert local_review['certificate_sha256'] == digest(PACKAGES[0][-2])
    assert local_review['complete_product_cases'] == 4
    assert local_review['complete_layers'] == 28 and local_review['state_domain_records'] == 1276
    assert local_review['state_domain_counts'] == [
        [8, 16, 24, 28, 28, 26, 38, 24, 0], [16, 64, 144, 280, 80, 48, 0],
        [8, 16, 24, 4, 8, 8], [16, 64, 144, 40, 72, 48]]
    assert len(local_review['mutation_rejections']) == 7
    assert local_review['length_one_seed_summary'] == [
        {'depth': 2, 'normalized_states': 2, 'raw_states': 8},
        {'depth': 3, 'normalized_states': 6, 'raw_states': 48}]
    assert local_review['length_one_inner_row_deletion_exact_on_interior_tail'] is True
    for authored, reviewed in zip(local['cases']+local['length_one_seed_cases'],
                                  local_review['state_domain_counts']):
        assert [len(layer) for layer in authored['layers']] == reviewed
    for data in (local, local_review):
        assert data['uniform_entry_bound_asserted'] is False
        assert data['all_width_growth_bound_asserted'] is False
        assert data['ordinary_lychrel_existence_asserted'] is False

    assert memory['status'] == 'parity_free_window_exact_margins_and_selected_raw_controls_verified'
    assert memory['summary'] == {'margin_types': 26, 'exact_endpoint_margins': 208,
                                 'selected_complete_raw_windows': 456, 'raw_columns': 1824}
    assert len(memory['exact_affine_endpoint_margins']) == 208
    nonnegative_certificates(memory['exact_affine_endpoint_margins'], 'u_v_constant')
    assert len(memory['selected_raw_controls']) == 456
    assert all(row['layer_counts'][-1] == 0 for row in memory['selected_raw_controls'])
    assert memory['global_extinction_asserted'] is False
    assert math_review['status'] == 'independent_mathematical_review_passed_no_unresolved_gap_found'
    assert math_review['source_bindings_verified'] == 33
    assert math_review['incoming_reset_reviewed'] is True
    assert math_review['exact_inner_row_deletion_reviewed'] is True
    assert math_review['lifted_memory_rederived'] is True
    assert math_review['parity_free_window_and_antipodal_scope_reviewed'] is True
    assert math_review['global_P1_extinction_asserted'] is False
    assert len(math_review['independent_affine_minimum_certificates']) == 26
    nonnegative_certificates(math_review['independent_affine_minimum_certificates'], 'minimum_u_v_constant')
    assert math_review['saved_local_audit']['universal_P3_witness_edges'] == 16
    assert math_review['saved_local_audit']['universal_P3_witness_affine_margins'] == 192

    assert short['schema'] == 'odd-higher-valuation-short-entry-v1'
    assert short_review['status'] == 'odd_higher_valuation_short_entry_independently_verified'
    assert short_review['blocking_findings'] == []
    assert short_review['certificate_sha256'] == digest(PACKAGES[3][-1])
    assert short_review['reusable_boundary_language_criterion_proved_in_review'] is True
    for data in (short, short_review):
        assert (data['base'], data['L'], data['minimum_initial_retained_width']) == (3507, 696, 1391)
        assert data['conditional_entry_bound_all_widths'] == 4
        assert data['arbitrary_auxiliary_termination_asserted'] is False
        assert data['ordinary_lychrel_construction_asserted'] is False
    a, r = short['minimum_width_languages'], short_review['minimum_width_languages']
    assert a['widths'] == r['widths'] == list(range(1395, 1389, -1))
    assert a['word_counts'] == r['exact_word_counts']
    assert a['word_counts'][0] == 24594591 and a['word_counts'][-2] > 0 and a['word_counts'][-1] == 0
    assert len(a['nodes']) == r['certificate_nodes'] == 3631
    assert r['all_saved_roots_independently_equal'] is True
    assert [r['horizon'] for r in short_review['short_horizon_controls']] == [1, 2, 3]
    assert all(r['final_source_language_empty'] for r in short_review['short_horizon_controls'])
    assert short_review['literal_witness']['stationary_prefix_flags'] == [False]*4+[True]
    assert short_review['literal_witness']['initial_leading_digit'] == 1751
    assert short_review['summary'] == {
        'complete_language_records': 4, 'complete_saved_language_roots': 15,
        'actual_finite_pullbacks': 11, 'certificate_nodes': 7841,
        'iterative_subset_states': 29403, 'iterative_subset_transitions': 59980,
        'processed_pair_layers': 7649, 'literal_maps': 4,
        'literal_digit_addition_columns': 11140, 'mutation_rejections': 5,
        'author_source_bindings_checked': 13}

    assert arithmetic['status'] == 'all_exact_obligations_passed'
    assert arithmetic['arithmetic']['valuation_three_classes'] == [[1, 1, 1], [1, 0, 5], [3, 1, 5], [3, 0, 1]]
    assert arithmetic['arithmetic']['temporal_witness_lifting_asserted'] is False
    assert arithmetic['uniform_local_counterexample']['raw_digit_affine_margins'] == 48
    bounded = arithmetic['bounded_memory_filter']
    assert [row['memory'] for row in bounded['excluded_memories']] == list(range(-73, 80, 8))
    assert all(row['obstructions'] for row in bounded['excluded_memories'])
    assert bounded['admitted_boundary_memory'] == -81
    assert bounded['admitted_boundary_numerator'] == 337
    assert bounded['admitted_boundary_lifts_to_all_family_members'] is True
    assert bounded['P1_extinction_asserted'] is False
    return sum(binding_counts)


def check_review_table(name, required):
    pattern = r'\|\s*`?([^|`\n]+?)`?\s*\|\s*`?([0-9a-f]{64})`?\s*\|'
    table = re.findall(pattern, (ROOT/name).read_text())
    paths = {path.strip() for path, _ in table}
    assert required <= paths and len(paths) == len(table), name
    for path, expected in table:
        assert digest(path.strip()) == expected, (name, path)
    return len(table)


def expected():
    old = inherited()
    source_count = check_reports()
    tables = {
        ARITHMETIC_REVIEW: check_review_table(ARITHMETIC_REVIEW, {PACKAGES[5][0], PACKAGES[5][-1]}),
        PAPER_REVIEW: check_review_table(PAPER_REVIEW, {PAPER, PACKAGES[0][0], PACKAGES[1][0], PACKAGES[4][0], PACKAGES[5][0]}),
    }
    names = inventory()-{MANIFEST}
    additions = names-old
    planned = {name for package in PACKAGES for name in package} | {PAPER, PAPER_REVIEW, AUDIT, CHECKER}
    assert additions == planned, ('unexpected inventory delta', additions ^ planned)
    assert len(additions) == 25 and len(names) == 2257
    check_text(additions | OVERVIEWS)
    subprocess.run(['git', 'diff', '--check'], cwd=ROOT, check=True)
    return {
        'status': 'higher_valuation_local_short_entry_and_arithmetic_checkpoint_verified',
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_direct_bindings': 2242,
        'preserved_unique_non_overview_paths': 2229, 'scope': SCOPE,
        'inherited_baseline_tests': 1254, 'inherited_previous_delta_tests': [28, 21, 14, 7],
        'inherited_suites_rerun': False, 'new_unittest_modules': [],
        'new_certificates_or_validation_reports': 7,
        'validation_source_bindings_checked': source_count,
        'review_table_source_binding_counts': tables,
        'local_complete_affine_products_independently_reconstructed': True,
        'short_entry_complete_languages_independently_reconstructed': True,
        'new_memory_and_local_proofs_separately_reviewed': True,
        'arithmetic_and_paper_separately_reviewed': True,
        'proof_assistant_formalization_asserted': False,
        'new_broad_bounded_scan_performed': False,
        'raw_replays_or_producers_rerun_at_integration': False,
        'validation_reports_sha256': {p: digest(p) for p in REPORT_HASHES},
        'proof_reviews_sha256': {p: digest(p) for p in [PACKAGES[2][0], PACKAGES[4][0], ARITHMETIC_REVIEW, PAPER_REVIEW]},
        'paper': PAPER, 'paper_sha256': digest(PAPER),
        'integration_audit': AUDIT, 'integration_audit_sha256': digest(AUDIT),
        'inventory_size_excluding_this_manifest': len(names), 'new_files': sorted(additions),
        'inherited_non_overview_files_sha256': {p: digest(p) for p in sorted(old-OVERVIEWS)},
        'new_files_sha256': {p: digest(p) for p in sorted(additions)},
        'overview_documents_sha256': {p: digest(p) for p in sorted(OVERVIEWS)},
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
        saved = read_json(MANIFEST)
        datetime.fromisoformat(saved.pop('verified_at_utc'))
        assert saved == data, 'checkpoint differs in evidence, scope, or inventory'
    print(json.dumps({'status': data['status'], 'manifest': MANIFEST,
                      'manifest_sha256': digest(MANIFEST), 'new_files': len(data['new_files']),
                      'validation_source_bindings': data['validation_source_bindings_checked'],
                      'review_table_bindings': sum(data['review_table_source_binding_counts'].values()),
                      'preserved_bindings': 2242}))


if __name__ == '__main__':
    main()
