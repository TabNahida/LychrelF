"""Bind complete pulse extinction and all-width stationary growth.

Verify saved exact evidence and the complete inherited inventory without
rerunning the finite scan, arithmetic producers, or historical test suites.
"""
from array import array
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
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

BASELINE = 'results/residual_pulse_checkpoint_verification.json'
BASELINE_SHA = 'b035d91c37a3b8cd2e457e98cc16d70472c735df47beb8e5c591257bc2c0df84'
MANIFEST = 'results/complete_pulse_checkpoint_verification.json'
PAPER = 'docs/odd-pulse-completion-research-continuation.md'
PAPER_REVIEW = 'docs/odd-pulse-completion-paper-review.md'
AUDIT = 'docs/odd-pulse-completion-integration-audit.md'
CHECKER = 'scripts/check_complete_pulse_checkpoint.py'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
PACKAGES = (
    ('docs/odd-pulse-finite-cover-scan.md',
     'scripts/odd-pulse-finite-cover-scan.cpp',
     'scripts/odd-pulse-finite-cover-controls.py',
     'results/odd-pulse-finite-cover-scan.json',
     'results/odd-pulse-finite-cover-benchmark.json',
     'results/odd-pulse-finite-cover-phases.u16.gz',
     'results/odd-pulse-finite-cover-controls.json'),
    ('docs/odd-pulse-finite-cover-review.md',
     'scripts/odd-pulse-finite-cover-review.cpp',
     'scripts/odd-pulse-finite-cover-review.py',
     'results/odd-pulse-finite-cover-review.json'),
    ('docs/odd-pulse-finite-arithmetic-even-orders.md',
     'scripts/validate_odd_pulse_finite_arithmetic_even_orders.py',
     'results/odd_pulse_finite_arithmetic_even_orders.json'),
    ('docs/odd-pulse-finite-arithmetic-even-orders-review.md',
     'scripts/review_odd_pulse_finite_arithmetic_even_orders.py',
     'results/odd_pulse_finite_arithmetic_even_orders_independent_review.json'),
    ('docs/odd-two-critical-growth-completion.md',
     'scripts/certify_odd_two_critical_growth_completion.py',
     'results/odd_two_critical_growth_completion_certificate.json.gz'),
    ('docs/odd-two-critical-growth-completion-review.md',
     'scripts/validate_odd_two_critical_growth_completion.py',
     'results/odd_two_critical_growth_completion_validation.json'),
)
REPORT_HASHES = (
    '1ffc589120b31140b8fe81bb4ad89c2a5fee4a3b18eb0a46a2b3323f69b5fc6a',
    '844988ec1d35c74382c50dbae8512149f44d7b3624758561340332c7f1d88700',
    'f504df8eec45709691d916bf81e2c8764b9e2a98d72ceb5df865551d85040d88',
    '55c6af6e0c7b601613d30b33159322fbdbdf95affceff15f676dfda2f7f5f3f3',
    'b80402479df7fcc258a87caaa026800f69c192346c2cc91e96904400a6f0d872',
    'ecf2ebee5822ccdf21e8562e388454f03530191728962de2833f87c862e1ccb4',
)
FAILURES = [28197, 41605, 125829, 153957, 163845, 267813, 449829,
            617093, 652805, 791845, 2621445, 3406053, 10496005,
            41893605, 41943045, 115050789, 167731205]
EVEN_MODULI = [1781, 2917, 3973, 4597, 4901, 5413, 5653, 6997, 8501,
               9461, 10933, 11861, 12037, 15493, 22453, 34229, 35381,
               36389, 50261, 52949, 63157, 65557, 117637, 139477,
               167557, 819397, 887653]
SCOPE = {
    'goal': 'Continue odd-base proof research; the research goal remains active.',
    'pulse_class': 'Stationary-positive odd b>=51, two critical sites, v2(b+5)=2.',
    'pulse_theorem': 'Complete first-site pulse superset extinct by J-1, both relative root parities, all earlier boundary histories.',
    'remaining_size_or_order_restriction_in_pulse_class': False,
    'exhaustive_partition': 'N>=2^28 analytic proof; L<=8004 complete bounded orders; remaining N<2^28 finite sufficient-window cover with all failures excluded.',
    'bounded_order_moduli': 36,
    'complete_qualifying_moduli_below_24037': 21,
    'minimum_qualifying_two_critical_modulus': 1781,
    'minimum_qualifying_two_critical_base': 887,
    'necessary_relation': 'Unrestricted four-edge necessary L-pair chain into S has penultimate word S.',
    'all_width_growth': 'S-depth>=d>=1 implies n>=2L+(2L-3)(d-1), for every initial retained width and defined iterate.',
    'unified_growth_class': 'Every stationary-positive odd b>=51 with v2(b+5)=2, with zero, one, or two critical sites.',
    'unified_growth_L': 'Length of the primitive stationary root word S; L=ord_N(-2) is specific to the qualifying two-critical class.',
    'zero_site_stronger_bound': 'n>=2L+(2L-1)(d-1); conditional first entry at most one map.',
    'minimum_initial_width_for_any_S_occurrence': '2L',
    'conditional_first_entry_maps': 3,
    'loss_and_recovery_excluded': True,
    'compatible_positive_stationary_block_growth_cycles_excluded': True,
    'open': 'Other valuations and reference structures, nonstationary infinite auxiliary trajectories, and connections to new ordinary Lychrel constructions.',
    'ordinary': 'No new ordinary Lychrel construction follows; earlier constructions elsewhere in the repository remain valid.',
}


def read_json(name):
    data = (ROOT/name).read_bytes()
    if name.endswith('.gz'):
        data = gzip.decompress(data)
    return json.loads(data)


def inherited():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = read_json(BASELINE)
    assert preserve(baseline) == 2216
    old = set(baseline['inherited_non_overview_files_sha256']) | set(baseline['new_files_sha256'])
    assert len(old) == 2201
    old |= OVERVIEWS | {BASELINE}
    assert len(old) == 2204 and old <= inventory()
    return old


def check_archive(scan, control, review):
    raw = gzip.decompress((ROOT/PACKAGES[0][-2]).read_bytes())
    assert len(raw) == 33551428 == review['phase_stream_bytes']
    raw_sha = sha256(raw).hexdigest()
    assert raw_sha == control['phase_archive']['uncompressed_sha256'] == review['phase_stream_sha256']
    phases = array('H')
    assert phases.itemsize == 2
    phases.frombytes(raw)
    if sys.byteorder != 'little':
        phases.byteswap()
    histogram = Counter(phases)
    assert len(phases) == 16775714 == (268435445-24037)//16+1
    assert histogram.pop(0) == 17
    assert {str(t): count for t, count in histogram.items()} == scan['first_hit_phase_histogram']
    assert {**scan['first_hit_phase_histogram'], '0': 17} == review['independent_scan']['histogram']
    assert sum(t*count for t, count in histogram.items()) == 492473576
    assert max(histogram) == 120 and histogram[120] == 3
    assert all(2 <= t <= 3998 and t % 2 == 0 for t in histogram)
    assert [24037+16*i for i, t in enumerate(phases) if t == 0] == FAILURES
    assert [24037+16*i for i, t in enumerate(phases) if t == 120] == control['phase_archive']['maximum_first_hit_moduli']
    assert review['full_phase_stream_byte_comparison'] is True


def check_reports():
    reports, counts = [], []
    for package, report_hash in zip(PACKAGES, REPORT_HASHES):
        name = package[-1]
        assert digest(name) == report_hash, name
        report = read_json(name)
        assert set(package[:-1]) <= set(report['source_sha256']), name
        for source, expected_hash in report['source_sha256'].items():
            assert digest(source) == expected_hash, (name, source)
        counts.append(len(report['source_sha256']))
        reports.append(report)
    assert counts == [13, 15, 12, 20, 13, 15]
    cover, cover_review, arithmetic, arithmetic_review, growth, growth_review = reports
    assert cover['status'] == 'finite_sufficient_window_archive_and_selected_controls_verified'
    assert cover_review['status'] == 'independent_complete_finite_cover_and_odd_root_closure_review_passed'
    assert cover_review['blocking_findings'] == []
    assert cover['finite_cover_failures'] == FAILURES
    assert cover['root_parities_for_local_cover'] == 'either'
    assert cover['all_previous_boundary_histories_allowed'] is True
    scan = read_json(PACKAGES[0][3])
    assert (scan['lower_inclusive'], scan['upper_exclusive'], scan['modulus_stride']) == (24037, 2**28, 16)
    assert (scan['moduli_tested'], scan['covered_moduli'], scan['cover_failures']) == (16775714, 16775697, 17)
    assert scan['tested_even_phase_points'] == cover_review['producer_phase_points_independently_reconstructed'] == 246261907
    assert [row['N'] for row in scan['failures']] == FAILURES
    assert (scan['size_guard_failures'], scan['phase_horizon_failures']) == (7, 10)
    assert cover_review['fraction_endpoint_controls'] == 144
    check_archive(scan, cover, cover_review)

    assert arithmetic['status'] == 'complete_even_bounded_orders_and_cover_arithmetic_exclusions_verified'
    assert arithmetic_review['status'] == 'independent_even_order_arithmetic_and_either_parity_closure_review_passed'
    assert arithmetic_review['blocking_findings'] == []
    classification = arithmetic['classification']
    assert classification['order_bound'] == 8004 and classification['h_bound'] == 2001
    assert classification['counts'] == arithmetic_review['counts'] == {
        'gcds': 1001, 'nontrivial': 626, 'divisors': 5037, 'congruence': 1052,
        'exact_order': 431, 'even_root': 83, 'positive': 27}
    assert classification['accepted'] == arithmetic_review['accepted']
    assert [row['N'] for row in classification['accepted']] == EVEN_MODULI
    assert len(arithmetic_review['all_gcd_recurrence_results']) == 1001
    assert len(arithmetic_review['independently_measured_candidate_orders']) == 1052
    assert arithmetic['extinction_certificates'] == arithmetic_review['extinction_certificates']
    for row in arithmetic['extinction_certificates']:
        assert row['extinction_by'] <= row['J_minus_1']
    centered = arithmetic['extinction_certificates'][0]
    assert (centered['N'], centered['t'], centered['S'], centered['required_survivor_memory'], centered['extinction_by']) == (1781, 90, 293, 439, 91)
    assert len(arithmetic_review['independently_derived_radial_windows']) == 26
    odd = read_json('results/odd-pulse-residual-arithmetic-controls.json')
    all_moduli = sorted(EVEN_MODULI+[r['N'] for r in odd['classification']['accepted']])
    assert len(all_moduli) == len(set(all_moduli)) == 36
    assert all_moduli == arithmetic['combined_bounded_order_moduli'] == arithmetic_review['combined_bounded_order_moduli']
    small = [n for n in all_moduli if n < 24037]
    assert len(small) == 21
    assert small == arithmetic['complete_moduli_below_24037'] == arithmetic_review['complete_moduli_below_24037']
    exclusion = arithmetic['finite_cover_failure_exclusions']
    assert exclusion == arithmetic_review['finite_cover_failure_exclusions']
    assert exclusion['failed_moduli'] == FAILURES and exclusion['all_failures_nonqualifying'] is True
    assert len(exclusion['nonunit_exclusions']) == 16
    assert exclusion['sole_unit_failure']['N'] == 617093
    assert arithmetic_review['qualifying_either_parity_first_pulse_class_closed_by_reviewed_composition'] is True
    assert arithmetic['local_f4_requires_root_parity'] is False

    assert growth['schema'] == 'odd-two-critical-growth-completion-v1'
    assert growth_review['status'] == 'odd_two_critical_growth_completion_independently_verified'
    assert growth_review['certificate_sha256'] == digest(PACKAGES[4][-1])
    assert growth_review['mathematical_implication_from_complete_first_pulse_extinction_reviewed'] is True
    assert growth_review['premise_E_is_required'] is True
    assert growth_review['unbounded_premise_E_established_by_this_checker'] is False
    assert growth_review['summary'] == {
        'control_bases': 3, 'necessary_interval_exclusions': 24, 'necessary_pullbacks': 51,
        'actual_short_width_horizons': 12, 'actual_finite_pullbacks': 30,
        'certificate_nodes': 181033, 'iterative_subset_states': 585884,
        'iterative_subset_transitions': 1290986, 'processed_pair_layers': 109455,
        'mutation_rejections': 5, 'author_source_bindings_checked': 13}
    assert [(r['base'], r['L']) for r in growth['controls']] == [(887, 204), (3327, 2220), (4191, 2796)]
    node_count = 0
    for authored, reviewed in zip(growth['controls'], growth_review['controls']):
        assert authored['base'] == reviewed['base'] and authored['L'] == reviewed['L']
        assert len(authored['necessary_exclusions']) == 8
        assert [r['maps'] for r in authored['short_source_horizons']] == [1, 2, 3, 4]
        for key, flag in (('necessary_exclusions', 'complete_predecessor_language_empty'),
                          ('short_source_horizons', 'actual_source_language_empty')):
            for a, r in zip(authored[key], reviewed[key]):
                assert r[flag] is True
                assert int(a['word_counts'][-1]) == 0
                assert len(a['nodes']) == r['certificate_nodes']
                node_count += len(a['nodes'])
    assert node_count == 181033
    for report in (growth, growth_review):
        assert report['finite_controls_used_as_unbounded_proof'] is False
        assert report['arbitrary_auxiliary_termination_asserted'] is False
        assert report['ordinary_lychrel_construction_asserted'] is False
    return sum(counts)


def check_paper_review():
    pattern = r'\|\s*`?([^|`\n]+?)`?\s*\|\s*`?([0-9a-f]{64})`?\s*\|'
    table = re.findall(pattern, (ROOT/PAPER_REVIEW).read_text())
    sources = {name.strip() for name, _ in table}
    assert {PAPER, PACKAGES[3][0], PACKAGES[5][0],
            'docs/odd-single-critical-growth.md', 'docs/odd-interval-centers.md'} <= sources
    assert len(sources) == len(table), 'duplicate review bindings'
    for name, value in table:
        assert digest(name.strip()) == value, name
    return len(table)


def expected():
    old = inherited()
    source_count = check_reports()
    table_count = check_paper_review()
    names = inventory()-{MANIFEST}
    additions = names-old
    planned = {name for package in PACKAGES for name in package} | {PAPER, PAPER_REVIEW, AUDIT, CHECKER}
    assert additions == planned, ('unexpected inventory delta', additions ^ planned)
    assert len(additions) == 27 and len(names) == 2231
    check_text(additions | OVERVIEWS)
    subprocess.run(['git', 'diff', '--check'], cwd=ROOT, check=True)
    return {
        'status': 'complete_pulse_and_all_width_growth_checkpoint_verified',
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_direct_bindings': 2216,
        'preserved_unique_non_overview_paths': 2201, 'scope': SCOPE,
        'inherited_baseline_tests': 1254, 'inherited_previous_delta_tests': [28, 21, 14, 7],
        'inherited_suites_rerun': False, 'new_unittest_modules': [],
        'authored_validation_reports_or_certificates': 3,
        'independent_checker_reports': 3, 'independent_paper_reviews': 1,
        'validation_source_bindings_checked': source_count,
        'table_review_source_bindings_checked': table_count,
        'complete_pulse_class_independently_reviewed': True,
        'all_width_growth_implication_independently_reviewed': True,
        'unified_valuation_two_corollary_independently_reviewed': True,
        'proof_assistant_formalization_asserted': False,
        'new_broad_bounded_sufficient_window_scan_performed': True,
        'new_scan_independently_reproduced_over_full_domain': True,
        'new_scan_moduli': 16775714,
        'new_scan_complete_stream_byte_comparison': True,
        'phase_stream_archive_rechecked_at_integration': True,
        'raw_replays_or_producers_rerun_at_integration': False,
        'proof_reviews_sha256': {p: digest(p) for p in [PACKAGES[i][0] for i in (1, 3, 5)]+[PAPER_REVIEW]},
        'validation_reports_sha256': {p[-1]: digest(p[-1]) for p in PACKAGES},
        'paper': PAPER, 'paper_sha256': digest(PAPER),
        'integration_audit': AUDIT, 'integration_audit_sha256': digest(AUDIT),
        'inventory_size_excluding_this_manifest': len(names), 'new_files': sorted(additions),
        'inherited_non_overview_files_sha256': {name: digest(name) for name in sorted(old-OVERVIEWS)},
        'new_files_sha256': {name: digest(name) for name in sorted(additions)},
        'overview_documents_sha256': {name: digest(name) for name in sorted(OVERVIEWS)},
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
        assert saved == data, 'checkpoint differs in sources, scope, or inventory'
    print(json.dumps({'status': data['status'], 'manifest': MANIFEST,
                      'manifest_sha256': digest(MANIFEST), 'new_files': len(data['new_files']),
                      'validation_source_bindings': data['validation_source_bindings_checked'],
                      'review_table_bindings': data['table_review_source_bindings_checked'],
                      'preserved_bindings': 2216}))


if __name__ == '__main__':
    main()
