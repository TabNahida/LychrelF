"""Delta checkpoint: preserve the passed baseline and verify only added research.

The frozen 1,254-test baseline is inherited by byte identity. This script
does not represent focused new tests as a rerun of that complete suite.
"""
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import argparse
import ast
import gzip
import json
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_prime_power_families import scope as family_scope, BOUND_FILES as FAMILY_FILES
from scripts.validate_odd_pulse_memory import verify_scope as pulse_scope, BOUND_FILES as PULSE_FILES
from scripts.validate_base122_period_ten import verify_scope as period_scope, BOUND_FILES as PERIOD_FILES

BASELINE = 'results/spatial_reset_checkpoint_verification.json'
BASELINE_SHA = 'eab7582a57cd3d67a8d9478443d307d19bf8fb244c279df3481cc3f0eaa849ac'
MANIFEST = 'results/prime_pulse_checkpoint_verification.json'
TEST_REPORT = 'results/prime_pulse_checkpoint_test_summary.json'
TEST_LOG = 'results/prime_pulse_checkpoint_tests.log'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
PACKAGES = ('odd_prime_power_families', 'odd_pulse_memory', 'base122_period_ten')
TEST_MODULES = tuple('tests.test_'+name for name in PACKAGES)
# These immutable reports were produced by the completed independent validators.
# Pin the entire reviewed report, including every metric and negative scope flag.
VALIDATION_REPORT_HASHES = {
    'odd_prime_power_families': 'b61796315ec2b9a09c7970a493c8be2d862fe16f53a452bb8c432b5b553136c4',
    'odd_pulse_memory': '8b7e1a5522212efd5afd52a45879f51b6212976fb0525c9ebaf9eb23a6cdebab',
    'base122_period_ten': 'e8aba77b129013c61785e0070385ae303a20e327d85727e27d5328507af9a40c',
}
SCOPE = {
    'goal': 'Continuing Lychrel exploration; research checkpoint, not goal completion.',
    'odd_family': 'b=(1781^k-7)/2 for k>=1 has exactly two critical sites; every positive valuation occurs in infinitely many members.',
    'odd_finite_centers': 'Each family member has (nu+1)^2 classified actual two-map intermediates by the imported finite-center theorem.',
    'odd_pulse': 'Uniform eight-state pulse seed and exact one-row tail reduction; uniform tail extinction and third reset remain open.',
    'base122': 'Complete period-ten graph; combined exclusion of coordinatewise eventually periodic exteriors with periods 1 through 12 for a hypothetical infinite broad finite-seed orbit.',
    'base122_rank_zero_return': 'Radius 102 requires exact image language L, padding rank zero, and initial width at least 204.',
    'unproved': 'No exclusion for all temporal periods, no aperiodic exclusion, no arbitrary finite-center termination, and no new ordinary Lychrel number.',
}


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def inventory():
    result = subprocess.run(['rg', '--files', '--hidden', '-g', '!.git', '-g', '!__pycache__'],
                            cwd=ROOT, text=True, capture_output=True, check=True)
    return set(result.stdout.splitlines())


def baseline():
    assert digest(BASELINE) == BASELINE_SHA
    data = json.loads((ROOT/BASELINE).read_text())
    assert preserve(data) == 3650
    old = set(data['audited_non_overview_inputs_sha256']) | OVERVIEWS | {BASELINE, data['repository_audit']}
    assert old <= inventory(), 'a frozen file disappeared'
    return data, old


def test_inputs(old):
    # These are the three suites' declared prerequisites and data. Other
    # exploratory scripts are inventoried, but are not called tested by them.
    required = FAMILY_FILES | PULSE_FILES | PERIOD_FILES | {
        'results/odd_prime_power_families_certificate.json',
        'results/odd_pulse_memory_certificate.json.gz',
        'results/base122_period_ten_certificate.json.gz',
        'results/base122_period_ten_graph.bin.gz',
    }
    return {name: digest(name) for name in sorted(required-old)}


def run_tests():
    _, old = baseline()
    before = test_inputs(old)
    started = time.monotonic()
    result = subprocess.run([sys.executable, '-B', '-m', 'unittest', *TEST_MODULES, '-v'],
                            cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (ROOT/TEST_LOG).write_text(result.stdout)
    match = re.search(r'\nRan (\d+) tests in ([0-9.]+)s\n', result.stdout)
    assert result.returncode == 0 and match and result.stdout.rstrip().endswith('OK'), result.stdout[-3000:]
    assert before == test_inputs(old), 'test inputs changed during execution'
    report = {'status': 'passed', 'test_scope': 'focused tests of the three added packages',
              'modules': list(TEST_MODULES), 'tests': int(match.group(1)),
              'unittest_seconds': float(match.group(2)), 'wrapper_seconds': time.monotonic()-started,
              'inherited_full_suite_tests': 1254, 'inherited_suite_rerun': False,
              'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
              'tested_inputs_sha256': before, 'log': TEST_LOG, 'log_sha256': digest(TEST_LOG)}
    (ROOT/TEST_REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': 'passed', 'focused_tests': report['tests'],
                      'inherited_tests': 1254, 'inherited_suite_rerun': False}))


def check_reports(old):
    report = json.loads((ROOT/TEST_REPORT).read_text())
    assert report['status'] == 'passed' and report['modules'] == list(TEST_MODULES)
    assert report['baseline'] == BASELINE and report['baseline_sha256'] == BASELINE_SHA
    assert report['inherited_full_suite_tests'] == 1254 and report['inherited_suite_rerun'] is False
    assert report['tested_inputs_sha256'] == test_inputs(old)
    assert report['log'] == TEST_LOG and report['log_sha256'] == digest(TEST_LOG)
    log = (ROOT/TEST_LOG).read_text()
    count = re.search(r'\nRan (\d+) tests in ([0-9.]+)s\n', log)
    assert count and int(count.group(1)) == report['tests'] and log.rstrip().endswith('OK')
    validations = {}
    for package in PACKAGES:
        name = 'results/'+package+'_validation.json'
        payload = (ROOT/name).read_bytes()
        assert sha256(payload).hexdigest() == VALIDATION_REPORT_HASHES[package], \
            'reviewed validation report changed: '+name
        data = json.loads(payload)
        expected_status = 'passed' if package == PACKAGES[0] else package+'_independently_verified'
        assert data['status'] == expected_status, name
        for source, expected in data.get('source_hashes', {}).items():
            assert digest(source) == expected, source
        certificate = 'results/'+package+'_certificate.json'+('' if package == PACKAGES[0] else '.gz')
        assert data['certificate_sha256'] == digest(certificate), name
        payload = (ROOT/certificate).read_bytes()
        if certificate.endswith('.gz'):
            payload = gzip.decompress(payload)
        record = json.loads(payload)
        assert record['checkpoint'] == BASELINE and record['checkpoint_sha256'] == BASELINE_SHA
        assert record['preserved_non_overview_bindings'] == 3650
        index = PACKAGES.index(package)
        assert set(record['source_hashes']) == (FAMILY_FILES, PULSE_FILES, PERIOD_FILES)[index]
        (family_scope, pulse_scope, period_scope)[index](record)
        if index:
            (pulse_scope, period_scope)[index-1](data)
        if index == 2:
            for container in (data, record):
                assert container['graph_artifact'] == 'results/base122_period_ten_graph.bin.gz'
                assert container['graph_artifact_sha256'] == digest(container['graph_artifact'])
        for source, expected in record['source_hashes'].items():
            assert digest(source) == expected, source
        validations[package] = {'report': name, 'report_sha256': digest(name),
                                'certificate': certificate, 'certificate_sha256': digest(certificate)}
    return report['tests'], validations


def check_added_text(names):
    forbidden = re.compile('[\x00-\x08\x0b-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2060-\u206f\ufeff]')
    non_english = re.compile('[\u0400-\u052f\u0590-\u08ff\u3040-\u30ff\u3400-\u9fff\uac00-\ud7af\uf900-\ufaff]')
    for name in sorted(names):
        if not name.endswith(('.py', '.cpp', '.md', '.json', '.log')):
            continue
        source = (ROOT/name).read_text()
        assert not forbidden.search(source), name
        assert not non_english.search(source), name
        assert not re.search(r'[ \t]+$', source, re.M), name
        if name.endswith('.py'):
            ast.parse(source, filename=name)
        if name.endswith('.json'):
            json.loads(source)
        if name.endswith('.md'):
            for target in re.findall(r'\[[^\]\n]*\]\(([^)\s]+)\)', source):
                if '://' in target or target.startswith('#'):
                    continue
                resolved = (ROOT/name).parent.joinpath(target.split('#')[0]).resolve()
                # The manifest is the one declared output of the current assembly.
                assert resolved == ROOT/MANIFEST or resolved.exists(), (name, target)


def check_exploration():
    name = 'results/odd_prime_pulse_tail_scout.json'
    payload = (ROOT/name).read_bytes()
    expected_hash = '469868e190bb26fcfc7ea6aef095bb52eb7910dd3bfd1eb37623f9735f59d7e4'
    assert sha256(payload).hexdigest() == expected_hash
    data = json.loads(payload)
    assert data['status'] == 'exploratory_producer_only_scout'
    assert data['exponents'] == list(range(1, 102, 4)) and data['column_cap'] == 10000
    for flag in ('complete_root_word_enumerated', 'uniform_extinction_asserted',
                 'uniform_three_row_reset_asserted', 'ordinary_lychrel_existence_asserted',
                 'independent_replay_asserted'):
        assert data[flag] is False
    assert len(data['source_sha256']) == 14
    for source, expected_hash in data['source_sha256'].items():
        assert digest(source) == expected_hash, source
    assert data['summary'] == {
        'controls': 26, 'empty_controls': 26, 'maximum_base_bits': 1090,
        'maximum_projected_rows': 16, 'total_processed_columns': 14385,
        'exceptional_endpoint_events': 0}
    for row, exponent in zip(data['records'], data['exponents'], strict=True):
        assert row['exponent'] == exponent
        assert int(row['base_decimal']) == (1781**exponent-7)//2
        assert row['status'] == 'empty' and row['independently_replayed'] is False
        assert row['processed_columns'] == len(row['layer_counts'])-1 <= 10000
        assert row['relative_extinction_phase'] == 2+row['processed_columns']
        assert row['layer_counts'][0] == 2 and row['layer_counts'][-1] == 0
        assert all(0 < count <= 16 for count in row['layer_counts'][:-1])
        assert row['observed_extinction_before_second_boundary'] is True
        assert row['relative_extinction_phase'] < 102*1781**(exponent-1)-2
        assert row['exceptional_normalized_endpoint_phases'] == []
    return {'result': name, 'result_sha256': digest(name),
            'scope': '26 bounded producer-only controls; provenance and summary checked, no independent arithmetic replay.',
            'included_in_focused_test_suite': False}


def expected():
    _, old = baseline()
    tests, validations = check_reports(old)
    exploration = check_exploration()
    names = inventory()-{MANIFEST}
    additions = names-old
    assert {module.replace('.', '/')+'.py' for module in TEST_MODULES} <= additions
    changed = additions | OVERVIEWS
    check_added_text(changed)
    subprocess.run(['git', 'diff', '--check'], cwd=ROOT, check=True)
    return {'status': 'prime_pulse_delta_checkpoint_verified', 'baseline': BASELINE,
            'baseline_sha256': BASELINE_SHA, 'preserved_non_overview_bindings': 3650,
            'baseline_full_suite_tests': 1254, 'baseline_suite_rerun': False,
            'focused_new_tests': tests, 'scope': SCOPE,
            'inventory_size_excluding_this_manifest': len(names),
            'new_files': sorted(additions),
            'inherited_non_overview_files_sha256': {name: digest(name) for name in sorted(old-OVERVIEWS)},
            'new_files_sha256': {name: digest(name) for name in sorted(additions)},
            'overview_documents_sha256': {name: digest(name) for name in sorted(OVERVIEWS)},
            'package_validations': validations,
            'exploratory_tail_scout': exploration,
            'test_report': TEST_REPORT, 'test_report_sha256': digest(TEST_REPORT),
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
        assert saved == data, 'delta checkpoint no longer matches files, scope, tests, or inventory'
    print(json.dumps({'status': data['status'], 'manifest': MANIFEST,
                      'manifest_sha256': digest(MANIFEST), 'added_files': len(data['new_files']),
                      'focused_tests': data['focused_new_tests'], 'old_bindings_preserved': 3650}))


if __name__ == '__main__':
    main()
