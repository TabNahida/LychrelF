"""Preserve the prime-pulse checkpoint and bind the new scalar-tail research.

Focused tests and new replay reports are distinguished from the inherited
1,254-test baseline and 28-test prior delta. No old suite is rerun here.
"""
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import argparse
import ast
import json
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/prime_pulse_checkpoint_verification.json'
BASELINE_SHA = 'efdd7d6fd0b107d4a176c8374294fdda52ac908322699ea4393bada3c4c563e5'
MANIFEST = 'results/scalar_pulse_checkpoint_verification.json'
TEST_REPORT = 'results/scalar_pulse_checkpoint_test_summary.json'
TEST_LOG = 'results/scalar_pulse_checkpoint_tests.log'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
MODULES = ('tests.test_odd_pulse_scalar', 'tests.test_odd_pulse_logarithmic_transient',
           'tests.test_odd_pulse_tail_range_controls')
REPORTS = ('results/odd_pulse_scalar_validation.json',
           'results/odd_pulse_logarithmic_transient_controls.json',
           'results/odd_pulse_tail_range_controls_validation.json',
           'results/odd_pulse_threshold_family_exploration.json')
SCOPE = {
    'goal': 'Continuing odd-base proof research; the research goal remains active.',
    'scalar': 'Exact existence projection through first outer boundary; at most 16 normalized rows strictly before it.',
    'transient': 'Closed full-fiber frontiers under m>=H_T+6; no base-independent constant extinction phase for the incoming-superset tail.',
    'conditional_extinction': 'Explicit A/D three-column sufficient interval, retaining integer discrepancy; inevitable encounter unproved.',
    'large_family': '26 local seed tails independently replayed with complete two-row raw arithmetic; no full large root words enumerated.',
    'range': '12499994 parameters in a single-producer scan; 141 selected raw replays; no qualifying q2 special control.',
    'threshold_family': 'Infinite local endpoint-hit family, with finite arithmetic nonmembership checks only for exponents 2 through 20.',
    'unproved': 'Uniform tail extinction, uniform boundary exclusion, third normalized reset, and ordinary Lychrel existence remain unproved.',
}


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def inventory():
    return set(subprocess.check_output(['rg', '--files', '--hidden', '-g', '!.git',
                                       '-g', '!__pycache__'], cwd=ROOT, text=True).splitlines())


def inherited():
    assert digest(BASELINE) == BASELINE_SHA
    data = json.loads((ROOT/BASELINE).read_text())
    assert preserve(data) == 1999
    old = set(data['inherited_non_overview_files_sha256']) | set(data['new_files_sha256'])
    assert len(old) == 1990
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
    assert before == test_inputs()
    report = {'status': 'passed', 'scope': 'focused new scalar/transient/range-control tests',
              'modules': list(MODULES), 'tests': int(count.group(1)),
              'unittest_seconds': float(count.group(2)), 'wrapper_seconds': time.monotonic()-started,
              'inherited_baseline_tests': 1254, 'inherited_previous_delta_tests': 28,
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
    assert report['inherited_baseline_tests'] == 1254 and report['inherited_previous_delta_tests'] == 28
    assert report['test_log'] == TEST_LOG and report['test_log_sha256'] == digest(TEST_LOG)
    log = (ROOT/TEST_LOG).read_text()
    count = re.search(r'\nRan (\d+) tests in ([0-9.]+)s\n', log)
    assert count and int(count.group(1)) == report['tests'] == 21 and log.rstrip().endswith('OK')
    payloads = []
    for name in REPORTS:
        data = json.loads((ROOT/name).read_text())
        for source, expected in data['source_sha256'].items():
            assert digest(source) == expected, source
        payloads.append(data)
    scalar, transient, selected, threshold = payloads
    assert scalar['status'] == 'odd_pulse_scalar_large_family_independently_replayed'
    assert scalar['summary'] == {'controls': 26, 'raw_columns': 14385, 'maximum_base_bits': 1090,
                                 'maximum_projected_rows': 16, 'boundary_hits': 0}
    assert scalar['complete_root_words_replayed'] is False
    assert scalar['uniform_extinction_asserted'] is False
    assert scalar['uniform_three_row_reset_asserted'] is False
    assert scalar['ordinary_lychrel_existence_asserted'] is False
    assert transient['tests_passed'] == 8
    assert transient['small_raw_columns']+transient['large_raw_columns'] == 9644
    assert transient['killer_interval_controls']+transient['killer_certified_examples'] == 1368
    assert transient['eventual_killer_interval_encounter_proved'] is False
    assert transient['uniform_tail_extinction_proved'] is False
    assert transient['third_normalized_reset_proved'] is False
    assert transient['ordinary_lychrel_existence_proved'] is False
    assert selected['status'] == 'passed' and selected['replayed_controls'] == len(selected['records']) == 141
    assert selected['full_range_independently_replayed'] is False
    assert selected['uniform_extinction_asserted'] is False
    assert selected['qualifying_two_critical_obstruction_controls'] == []
    scout = json.loads((ROOT/'results/odd_pulse_tail_range_scout.json').read_text())
    assert scout['parameter_count'] == 12499994 and scout['processed_columns'] == 359356505
    assert len(scout['special_controls']) == 123
    assert scout['full_range_independently_replayed'] is False and scout['uniform_extinction_asserted'] is False
    assert [row['exponent'] for row in threshold['records']] == list(range(2, 21))
    assert threshold['qualifying_members_found'] == 0
    assert threshold['all_exponent_arithmetic_exclusion_asserted'] is False
    assert threshold['uniform_endpoint_exclusion_asserted'] is False
    assert threshold['ordinary_lychrel_existence_asserted'] is False
    review = json.loads((ROOT/'results/odd_pulse_scalar_transient_review.json').read_text())
    assert review['status'] == 'mathematical_review_passed'
    assert digest(review['review_file']) == review['review_sha256']
    for source, expected in review['reviewed_sha256'].items():
        assert digest(source) == expected, source
    return report['tests']


def check_text(names):
    forbidden = re.compile('[\x00-\x08\x0b-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2060-\u206f\ufeff]')
    non_english = re.compile('[\u0400-\u052f\u0590-\u08ff\u3040-\u30ff\u3400-\u9fff\uac00-\ud7af\uf900-\ufaff]')
    for name in sorted(names):
        if not name.endswith(('.md', '.py', '.cpp', '.json', '.log')):
            continue
        text = (ROOT/name).read_text()
        assert not forbidden.search(text) and not non_english.search(text), name
        assert not re.search(r'[ \t]+$', text, re.M), name
        if name.endswith('.py'):
            ast.parse(text, filename=name)
        if name.endswith('.json'):
            json.loads(text)
        if name.endswith('.md'):
            for target in re.findall(r'\[[^\]\n]*\]\(([^)\s]+)\)', text):
                if '://' in target or target.startswith('#'):
                    continue
                assert (ROOT/name).parent.joinpath(target.split('#')[0]).exists(), (name, target)


def expected():
    old = inherited()
    tests = check_reports()
    names = inventory()-{MANIFEST}
    additions = names-old
    check_text(additions | OVERVIEWS)
    subprocess.run(['git', 'diff', '--check'], cwd=ROOT, check=True)
    return {'status': 'scalar_pulse_delta_checkpoint_verified', 'baseline': BASELINE,
            'baseline_sha256': BASELINE_SHA, 'preserved_non_overview_direct_bindings': 1999,
            'preserved_unique_non_overview_paths': 1990, 'scope': SCOPE,
            'inherited_baseline_tests': 1254, 'inherited_previous_delta_tests': 28,
            'inherited_suites_rerun': False, 'focused_new_tests': tests,
            'test_report': TEST_REPORT, 'test_report_sha256': digest(TEST_REPORT),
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
                      'focused_tests': tests if (tests := data['focused_new_tests']) else 0,
                      'preserved_bindings': 1999}))


if __name__ == '__main__':
    main()
