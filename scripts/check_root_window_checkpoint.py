"""Preserve the lift-atlas checkpoint and bind the root-window proof delta.

Only the new seven-test suite is run. Expensive prior reports are verified
through their source bindings; the infinite-family proof is not a scan.
"""
from datetime import datetime, timezone
import argparse
import json
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.check_scalar_pulse_checkpoint import check_text, digest, inventory
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/lift_atlas_checkpoint_verification.json'
BASELINE_SHA = '113fc2aed84f88c3397eb3216a32eef1f95b833343a51ee0730578153c9c30eb'
MANIFEST = 'results/root_window_checkpoint_verification.json'
TEST_REPORT = 'results/root_window_checkpoint_test_summary.json'
TEST_LOG = 'results/root_window_checkpoint_tests.log'
PAPER = 'docs/odd-pulse-root-window-research-continuation.md'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
MODULES = ('tests.test_odd_pulse_root_window',)
REVIEWS = ('docs/odd-pulse-family-extinction-review.md',
           'docs/odd-pulse-cocycle-and-recovery-review.md',
           'docs/odd-pulse-root-window-review.md')
REPORTS = ('results/odd_pulse_critical_root_cocycle.json',
           'results/odd_pulse_signed_root_controls.json',
           'results/odd_pulse_fiber_recovery_validation.json',
           'results/odd_threshold_odd_order_obstruction.json',
           'results/odd_pulse_family_extinction.json')
SCOPE = {
    'goal': 'Continue odd-base proof research; the research goal remains active.',
    'cocycle': 'Every raw history obeys |Z_t|<=floor((t-2)/3) and |s_t|<=2t-3+4*floor((t-2)/3); exact formal base-four quotient identities are separate from actual switched memory.',
    'root_window': 'Even signed-root survival through both preceding and root columns requires |s_t|>=m-6, regardless of earlier endpoints.',
    'family': 'For every k>=1, k=1 modulo4, N=1781^k has even root visits and uniform pulse extinction by P-3; the comparison has margin (421u+43)/4>=116.',
    'reset': 'For that family the third normalized reset and exclusion of fourth avoiding chains hold in the complete necessary L-pair inverse-prefix relation.',
    'odd_local': '6661^k supports arbitrarily long two-sided local raw windows with absolute memory bounds and mod4 compatibility; exact seed reachability and the centered correction band are not asserted.',
    'fiber': 'Two interior states between boundary contacts suffice for raw lifting; one does not suffice in general.',
    'threshold': 'n77 is nonqualifying by the odd-order divisor1619;809 exponent classes excluded without large-factor primality.',
    'evidence': 'Archived raw controls and new arithmetic certificates have distinct scopes; large root words and old expensive scans were not repeated.',
    'unproved': 'All-qualifying-odd-base extinction, unrestricted all-width entry bounds, arbitrary auxiliary termination, and ordinary Lychrel existence remain open.',
}


def inherited():
    assert digest(BASELINE) == BASELINE_SHA
    data = json.loads((ROOT/BASELINE).read_text())
    assert preserve(data) == 2052
    old = set(data['inherited_non_overview_files_sha256']) | set(data['new_files_sha256'])
    assert len(old) == 2044
    old |= OVERVIEWS | {BASELINE}
    assert old <= inventory()
    return old


def test_inputs():
    old = inherited()
    return {name: digest(name) for name in sorted(inventory()-old)
            if name.endswith(('.py', '.cpp'))}


def run_tests():
    before = test_inputs()
    started = time.monotonic()
    result = subprocess.run([sys.executable, '-B', '-m', 'unittest', *MODULES, '-v'],
                            cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    (ROOT/TEST_LOG).write_text(result.stdout)
    count = re.search(r'\nRan (\d+) tests in ([0-9.]+)s\n', result.stdout)
    assert result.returncode == 0 and count and result.stdout.rstrip().endswith('OK'), result.stdout[-3000:]
    assert int(count.group(1)) == 7
    assert before == test_inputs(), 'new code changed during focused tests'
    report = {'status': 'passed', 'scope': 'focused new signed-root window tests',
              'modules': list(MODULES), 'tests': 7,
              'unittest_seconds': float(count.group(2)), 'wrapper_seconds': time.monotonic()-started,
              'inherited_baseline_tests': 1254, 'inherited_previous_delta_tests': [28, 21, 14],
              'inherited_suites_rerun': False, 'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
              'tested_new_code_sha256': before, 'test_log': TEST_LOG, 'test_log_sha256': digest(TEST_LOG)}
    (ROOT/TEST_REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'tests': report['tests'], 'status': report['status']}))


def check_reports():
    report = json.loads((ROOT/TEST_REPORT).read_text())
    assert report['status'] == 'passed' and report['modules'] == list(MODULES)
    assert report['tested_new_code_sha256'] == test_inputs()
    assert report['baseline'] == BASELINE and report['baseline_sha256'] == BASELINE_SHA
    assert report['inherited_suites_rerun'] is False
    assert report['inherited_baseline_tests'] == 1254 and report['inherited_previous_delta_tests'] == [28, 21, 14]
    assert report['test_log'] == TEST_LOG and report['test_log_sha256'] == digest(TEST_LOG)
    log = (ROOT/TEST_LOG).read_text()
    count = re.search(r'\nRan (\d+) tests in ([0-9.]+)s\n', log)
    assert count and int(count.group(1)) == report['tests'] == 7 and log.rstrip().endswith('OK')
    payloads = []
    for name in REPORTS:
        data = json.loads((ROOT/name).read_text())
        assert data['source_sha256'], name
        for source, expected_hash in data['source_sha256'].items():
            assert digest(source) == expected_hash, source
        payloads.append(data)
    cocycle, visits, fiber, divisor, family = payloads
    assert cocycle['status'] == 'bounded_critical_root_cocycle_controls_passed'
    assert len(cocycle['controls']) == 19
    assert sum(row['formal_reference_phases_checked'] for row in cocycle['controls']) == 39103
    assert cocycle['exceptional_spacing_controls']['exceptional_source_columns'] == 3840
    potential = cocycle['signed_exception_potential']
    assert len(potential['vertices']) == 8 and len(potential['edge_inequalities']) == 16
    assert all(edge['three_delta_minus_one'] <= edge['potential_difference']
               for edge in potential['edge_inequalities'])
    assert potential['finite_path_enumeration_used_as_unbounded_proof'] is False
    assert cocycle['signed_exception_correction_bound'] == 'floor((t-2)/3)'
    assert [r['survives_to_J'] for r in cocycle['raw_relaxed_root_controls']] == [True, False]
    assert all(r['critical_seed_reachability_asserted'] is False for r in cocycle['raw_relaxed_root_controls'])
    assert visits['status'] == 'targeted_signed_root_controls_completed'
    assert digest(REPORTS[1]) == '073a73a42ed4edae6e55f9699f542b1ee23d970d433eb2ac66d2fb23e950be80'
    summary = visits['summary']
    assert summary == {
        'distinct_archived_bases': 44, 'small_complete_formal_reference_controls': 19,
        'large_family_location_controls_including_overlap': 26,
        'signed_visits_after_archived_extinction': 44, 'small_even_visits': 14,
        'small_odd_visits': 5, 'formal_residue_restarted_windows': 152,
        'all_small_radius16_formal_windows_empty': True,
        'odd_unrestricted_raw_windows_empty': 5,
        'small_minimum_visit_minus_archived_extinction': 15}
    for flag in ('uniform_root_window_extinction_asserted', 'formal_cocycle_after_extinction_is_actual_asserted',
                 'new_root_to_seed_replay_performed', 'large_root_cycles_enumerated',
                 'new_large_range_scan_performed', 'ordinary_lychrel_existence_asserted'):
        assert visits[flag] is False, flag
    assert fiber['status'] == 'raw_interior_fiber_recovery_verified'
    assert fiber['summary'] == {'exhaustive_one_column_controls': 18048,
                                'one_column_controls_with_boundary_source': 2560,
                                'exhaustive_two_column_controls': 24832, 'false_scalar_continuations': 20}
    assert fiber['qualifying_boundary_spacing_proved'] is False
    assert fiber['false_positive_reference_word_realization_asserted'] is False
    assert divisor['status'] == 'odd_order_divisor_exclusion_certified'
    assert divisor['exponent'] == 77 and divisor['divisor'] == 1619
    assert divisor['odd_annihilating_exponent'] == 809
    classes = divisor['infinite_exponent_classes']
    assert classes['period'] == 1309771 and classes['residue_count'] == len(set(classes['residues'])) == 809
    assert divisor['qualifying_two_critical_root_member'] is False
    for flag in ('large_factor_primality_used', 'exact_generator_order_used',
                 'historical_record_modified', 'all_threshold_exponents_excluded_asserted'):
        assert divisor[flag] is False, flag
    assert family['status'] == 'infinite_family_extinction_arithmetic_certified'
    assert family['unbounded_inequality']['minimum_margin'] == 116
    assert family['summary'] == {'archived_controls_checked': 19,
                                 'whole_half_arc_criterion_passes': 4, 'visit_specific_criterion_passes': 11}
    for flag in ('family_uniform_tail_extinction_proved', 'family_third_normalized_reset_proved',
                 'family_fourth_avoiding_prefix_chain_excluded', 'prior_exceptional_histories_allowed'):
        assert family[flag] is True, flag
    for flag in ('all_exponent_statement_is_finite_extrapolation', 'new_raw_tail_replay_performed',
                 'large_root_words_enumerated', 'actual_root_to_seed_equality_required',
                 'all_qualifying_odd_bases_extinction_proved', 'unrestricted_all_width_entry_bound_proved',
                 'arbitrary_auxiliary_termination_proved', 'ordinary_lychrel_existence_proved',
                 'proof_assistant_formalization'):
        assert family[flag] is False, flag
    return report['tests']


def check_review_bindings():
    count = 0
    for name in REVIEWS:
        text = (ROOT/name).read_text()
        for source, expected_hash in re.findall(r'\| `([^`]+)` \| `([0-9a-f]{64})` \|', text):
            assert digest(source) == expected_hash, (name, source)
            count += 1
    assert count >= 9
    return count


def expected():
    old = inherited()
    tests = check_reports()
    review_bindings = check_review_bindings()
    names = inventory()-{MANIFEST}
    additions = names-old
    check_text(additions | OVERVIEWS)
    subprocess.run(['git', 'diff', '--check'], cwd=ROOT, check=True)
    return {'status': 'root_window_delta_checkpoint_verified', 'baseline': BASELINE,
            'baseline_sha256': BASELINE_SHA, 'preserved_non_overview_direct_bindings': 2052,
            'preserved_unique_non_overview_paths': 2044, 'scope': SCOPE,
            'inherited_baseline_tests': 1254, 'inherited_previous_delta_tests': [28, 21, 14],
            'inherited_suites_rerun': False, 'expensive_targeted_replay_rerun_at_integration': False,
            'focused_new_tests': tests, 'test_report': TEST_REPORT,
            'test_report_sha256': digest(TEST_REPORT), 'reviewed_source_bindings_checked': review_bindings,
            'proof_reviews_sha256': {name: digest(name) for name in REVIEWS},
            'paper': PAPER, 'paper_sha256': digest(PAPER),
            'validation_reports_sha256': {name: digest(name) for name in REPORTS},
            'inventory_size_excluding_this_manifest': len(names), 'new_files': sorted(additions),
            'inherited_non_overview_files_sha256': {name: digest(name) for name in sorted(old-OVERVIEWS)},
            'new_files_sha256': {name: digest(name) for name in sorted(additions)},
            'overview_documents_sha256': {name: digest(name) for name in sorted(OVERVIEWS)},
            'english_text_and_local_links_checked': True, 'git_diff_check_passed': True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--run-tests', action='store_true')
    mode.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if args.run_tests:
        run_tests()
        return
    data = expected()
    if args.write:
        data['verified_at_utc'] = datetime.now(timezone.utc).isoformat()
        (ROOT/MANIFEST).write_text(json.dumps(data, indent=2)+'\n')
    else:
        saved = json.loads((ROOT/MANIFEST).read_text())
        datetime.fromisoformat(saved.pop('verified_at_utc'))
        assert saved == data, 'checkpoint no longer matches files, scope, tests, or inventory'
    print(json.dumps({'status': data['status'], 'manifest': MANIFEST,
                      'manifest_sha256': digest(MANIFEST), 'new_files': len(data['new_files']),
                      'focused_tests': data['focused_new_tests'], 'preserved_bindings': 2052}))


if __name__ == '__main__':
    main()
