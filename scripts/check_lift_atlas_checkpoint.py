"""Preserve the scalar checkpoint and bind the endpoint-memory research delta.

The inherited suites are not rerun. New focused tests, prior raw replay
reports, mathematical scope, and the complete new inventory are checked.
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

BASELINE = 'results/scalar_pulse_checkpoint_verification.json'
BASELINE_SHA = '8cc6ad907694dbb166712d2efd9f564bdc9c2d7c174d6c8d1c3644aee6be9d37'
MANIFEST = 'results/lift_atlas_checkpoint_verification.json'
TEST_REPORT = 'results/lift_atlas_checkpoint_test_summary.json'
TEST_LOG = 'results/lift_atlas_checkpoint_tests.log'
AUDIT = 'docs/odd-pulse-lift-atlas-audit.md'
PAPER = 'docs/odd-pulse-memory-research-continuation.md'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
MODULES = ('tests.test_odd_pulse_lifted_memory', 'tests.test_odd_pulse_extinction_atlas')
REPORTS = ('results/odd_pulse_memory_lift_validation.json',
           'results/odd_pulse_extinction_atlas_analysis.json',
           'results/odd_pulse_root_orbit_obstruction.json',
           'results/odd_pulse_root_arithmetic_cocycle.json')
SCOPE = {
    'goal': 'Continue odd-base proof research; the research goal remains active.',
    'memory': 'Necessary pathwise integer lift through exceptional endpoints while inner-row deletion applies; |s_t|<=6t-11 and at most min(8(b+2),24(3t-5)) normalized rows.',
    'extinction': 'Early A/D sufficient interval now allows earlier exceptional histories; no inevitable timely visit is proved.',
    'atlas': 'Exact boundary-free L/U/F occupancy table with four labels; 2^(n-1) first fatal excursion words of each length n>=2.',
    'counterexamples': 'Qualifying b1455 and family k5 tails die without a nonempty encounter of the full three-A/D criterion.',
    'root_obstruction': 'An explicit positive non-root two-critical cycle reaches an endpoint; actual Q-root critical membership cannot be dropped.',
    'cocycle': 'Necessary signed base-four parity-digit sum through ordinary boundaries; separate formal full-cycle symmetry and actual-root 3K visit to 5 or10.',
    'evidence': '184 tagged raw controls, archived atlas comparison, and bounded arithmetic/raw controls; no new full-range or root-to-seed replay.',
    'unproved': 'Uniform odd two-critical tail extinction, uniform endpoint exclusion, third normalized reset, and ordinary Lychrel existence remain unproved.',
}


def inherited():
    assert digest(BASELINE) == BASELINE_SHA
    data = json.loads((ROOT/BASELINE).read_text())
    assert preserve(data) == 2018
    old = set(data['inherited_non_overview_files_sha256']) | set(data['new_files_sha256'])
    assert len(old) == 2016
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
    assert int(count.group(1)) == 14
    assert before == test_inputs(), 'new code changed during focused tests'
    report = {'status': 'passed', 'scope': 'focused new lifted-memory and occupancy-atlas tests',
              'modules': list(MODULES), 'tests': int(count.group(1)),
              'unittest_seconds': float(count.group(2)), 'wrapper_seconds': time.monotonic()-started,
              'inherited_baseline_tests': 1254, 'inherited_previous_delta_tests': [28, 21],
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
    assert report['inherited_baseline_tests'] == 1254 and report['inherited_previous_delta_tests'] == [28, 21]
    assert report['test_log'] == TEST_LOG and report['test_log_sha256'] == digest(TEST_LOG)
    log = (ROOT/TEST_LOG).read_text()
    count = re.search(r'\nRan (\d+) tests in ([0-9.]+)s\n', log)
    assert count and int(count.group(1)) == report['tests'] == 14 and log.rstrip().endswith('OK')
    payloads = []
    for name in REPORTS:
        data = json.loads((ROOT/name).read_text())
        assert data['source_sha256'], name
        for source, expected_hash in data['source_sha256'].items():
            assert digest(source) == expected_hash, source
        payloads.append(data)
    memory, atlas, obstruction, cocycle = payloads
    assert memory['status'] == 'complete_raw_paths_with_lifted_memory_replayed'
    assert memory['summary'] == {
        'distinct_controls': 184, 'processed_columns': 19267,
        'raw_stack_occurrences': 314276, 'tagged_stack_occurrences': 314276,
        'exceptional_raw_edges': 482, 'maximum_base_bits': 1090,
        'maximum_memory_tags_per_raw_stack': 1, 'maximum_distinct_memories': 3,
        'maximum_normalized_rows': 48}
    assert len(memory['records']) == len({r['base_decimal'] for r in memory['records']}) == 184
    for flag in ('imports_new_producer_arithmetic', 'root_to_seed_reachability_replayed',
                 'full_range_independently_replayed', 'uniform_extinction_asserted',
                 'uniform_third_reset_asserted', 'ordinary_lychrel_existence_asserted'):
        assert memory[flag] is False, flag
    assert atlas['status'] == 'archived_tail_atlas_comparison_passed'
    for key, value in {'archived_records': 45, 'distinct_bases': 44, 'family_records': 26,
                       'family_three_a_d_covered': 3, 'small_records': 19, 'small_three_a_d_covered': 4,
                       'distinct_three_a_d_covered': 6, 'archived_columns_reclassified': 14679,
                       'maximum_terminal_excursion_length': 5, 'new_raw_counterexample_replays': 2,
                       'new_raw_stack_occurrences': 2664}.items():
        assert atlas['summary'][key] == value, key
    assert len(atlas['records']) == 45 and len(atlas['counterexample_controls']) == 2
    for flag in ('uniform_tail_extinction_asserted', 'uniform_exact_three_a_d_encounter_asserted',
                 'uniform_five_column_terminal_excursion_bound_asserted', 'new_full_range_scan_performed'):
        assert atlas[flag] is False, flag
    assert obstruction['status'] == 'exact_root_membership_obstruction_verified'
    assert obstruction['base'] == 412316860271 and obstruction['modulus'] == 824633720549
    assert obstruction['stationary_cycle_length'] == 7353832980
    assert obstruction['actual_Q_root_stationary_positive'] is True
    assert obstruction['actual_Q_root_critical_count'] == 0
    assert obstruction['separate_legal_stationary_cycle_critical_count'] == 2
    assert obstruction['raw_endpoint_control']['first_boundary_phase'] == 37
    assert obstruction['raw_endpoint_control']['root_to_seed_reachability_asserted'] is False
    for flag in ('complete_stationary_cycle_enumerated', 'target_positive_two_critical_root_conjecture_refuted',
                 'uniform_endpoint_exclusion_asserted', 'ordinary_lychrel_existence_asserted'):
        assert obstruction[flag] is False, flag
    assert cocycle['status'] == 'bounded_raw_and_arithmetic_cocycle_controls_passed'
    assert cocycle['ordinary_digit_controls'] == {'base_interval': [3, 101], 'odd_bases': 50, 'ordinary_states': 5300}
    assert len(cocycle['antipodal_controls']) == 26 and len(cocycle['raw_tail_controls']) == 2
    ordinary, exceptional = cocycle['raw_tail_controls']
    assert ordinary['base'] == 6340991 and ordinary['ordinary_boundary_phases'] == [28]
    assert ordinary['stop_phase'] == 31 and ordinary['layers'][-1]['raw_rows'] == 0
    assert exceptional['base'] == 55 and exceptional['stop_phase'] == 6
    assert exceptional['first_exception_landmark_raw_edges'] == 5
    assert cocycle['necessary_lift_continues_through_ordinary_boundaries'] is True
    for flag in ('exact_scalar_existence_after_boundary_asserted', 'uniform_endpoint_exclusion_asserted',
                 'uniform_extinction_asserted', 'ordinary_lychrel_existence_asserted'):
        assert cocycle[flag] is False, flag
    return report['tests']


def expected():
    old = inherited()
    tests = check_reports()
    names = inventory()-{MANIFEST}
    additions = names-old
    check_text(additions | OVERVIEWS)
    subprocess.run(['git', 'diff', '--check'], cwd=ROOT, check=True)
    return {'status': 'lift_atlas_delta_checkpoint_verified', 'baseline': BASELINE,
            'baseline_sha256': BASELINE_SHA, 'preserved_non_overview_direct_bindings': 2018,
            'preserved_unique_non_overview_paths': 2016, 'scope': SCOPE,
            'inherited_baseline_tests': 1254, 'inherited_previous_delta_tests': [28, 21],
            'inherited_suites_rerun': False, 'focused_new_tests': tests,
            'test_report': TEST_REPORT, 'test_report_sha256': digest(TEST_REPORT),
            'proof_audit': AUDIT, 'proof_audit_sha256': digest(AUDIT),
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
                      'focused_tests': data['focused_new_tests'], 'preserved_bindings': 2018}))


if __name__ == '__main__':
    main()
