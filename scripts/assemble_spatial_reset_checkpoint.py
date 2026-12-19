"""Bind enlarged critical reset windows and exact spatial carry normalization."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path

from audit_spatial_reset_checkpoint import previous, NEW_ARTIFACTS, NEW_BINARY_ARTIFACTS, PACKAGES

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/threshold_checkpoint_verification.json'
OLD_SHA = '333022587057aa022c5bda66d4a7a4e6668c5b26d3651663d0ae5a085c385dda'
AUDIT = 'results/spatial_reset_repository_audit.json'
TESTS = 'results/spatial_reset_checkpoint_test_summary.json'
OUTPUT = 'results/spatial_reset_checkpoint_verification.json'
PROOFS = ('docs/odd-two-critical-reset.md', 'docs/base122-spatial-normalization.md')
ARTIFACTS = tuple('results/'+name for name in NEW_ARTIFACTS+NEW_BINARY_ARTIFACTS)
GRAPH_FIELDS = ('period', 'vertices', 'edges', 'maximum_dead_rank',
                'rank_zero_selected_states', 'rank_zero_maximum_remaining_rank',
                'rank_zero_return_radius')
GRAPH_METRICS = (
    (1, 8, 8, -1, 0, -1, 4), (2, 10, 12, 0, 0, -1, 4),
    (3, 18, 26, 2, 0, -1, 4), (4, 16, 36, 0, 0, -1, 4),
    (5, 1216, 1248, 28, 19, 25, 30), (6, 558, 634, 11, 34, 8, 13),
    (7, 180, 324, 7, 9, 4, 9), (8, 154, 454, 4, 19, 1, 6),
    (9, 394, 998, 6, 42, 3, 8), (11, 922, 3102, 6, 107, 3, 8),
    (12, 38754, 44216, 30, 803, 27, 32),
)
REPORT_FIELDS = {
    'odd_two_critical_reset': {
        'unbounded_symbolic_cases': 32, 'symbolic_state_domains': 116576,
        'parameter_upper_bound': None, 'whole_root_control_bases': 19,
        'whole_root_layers': 30778, 'whole_root_state_occurrences': 5637363,
        'normalized_boundary_states_per_base': 64,
        'imports_new_producer_arithmetic': False,
    },
    'base122_spatial_normalization': {
        'verified': True, 'raw_columns_checked': 474336,
        'reduced_columns_checked': 238632,
        'complete_graphs': [dict(zip(GRAPH_FIELDS, values)) for values in GRAPH_METRICS],
        'imports_new_producer_arithmetic': False,
    },
}


def read(name):
    payload = (ROOT/name).read_bytes()
    return json.loads(gzip.decompress(payload) if name.endswith('.gz') else payload)


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def without_hashes(value):
    if isinstance(value, dict):
        return {key: without_hashes(item) for key, item in value.items()
                if not key.endswith('sha256') and key != 'source_hashes'}
    if isinstance(value, list):
        return [without_hashes(item) for item in value]
    return value


def require_fields(data, expected):
    def same(actual, wanted):
        if type(actual) is not type(wanted):
            return False
        if isinstance(wanted, dict):
            return set(actual) == set(wanted) and all(same(actual[k], v) for k, v in wanted.items())
        if isinstance(wanted, list):
            return len(actual) == len(wanted) and all(same(a, b) for a, b in zip(actual, wanted))
        return actual == wanted
    for key, value in expected.items():
        assert key in data and same(data[key], value), key


def check_packages():
    """Bind exact independently checked package scopes and fresh source hashes."""
    from importlib import import_module
    validations = {}
    for package in PACKAGES:
        filename = 'results/'+package+'_certificate.json.gz'
        certificate = read(filename)
        validation = read('results/'+package+'_validation.json')
        checker = import_module('validate_'+package)
        assert set(certificate['source_hashes']) == checker.BOUND_FILES
        assert validation['status'] == package+'_independently_verified'
        assert validation['certificate'] == filename
        assert validation['certificate_sha256'] == digest(filename)
        for data in (certificate, validation):
            assert data['checkpoint'] == OLD and data['checkpoint_sha256'] == OLD_SHA
            assert data['preserved_non_overview_bindings'] == 3606
            checker.verify_scope(data)
        for name, expected in certificate['source_hashes'].items():
            assert digest(name) == expected, (package, name)
        require_fields(validation, REPORT_FIELDS[package])
        validations[package] = without_hashes(validation)
    return validations


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'spatial_reset_repository_audit_passed'
    assert not audit['errors'] and audit['git_diff_check_passed']
    assert audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_threshold_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 3606
    assert set(audit['new_artifacts_checked']) == {Path(name).name for name in ARTIFACTS}
    assert tests['status'] == 'full_suite_passed'
    assert tests['source_files_unchanged_during_test_run']
    assert tests['tested_implementation_sha256'] == audit['current_implementation_sha256']
    assert tests['auxiliary_sources_sha256'] == audit['auxiliary_sources_sha256']
    assert digest(tests['log']) == tests['log_sha256']
    snapshot = audit['audited_files_sha256']
    excluded = {AUDIT, OUTPUT, TESTS, tests['log']}
    assert set(tests['result_input_exclusions']) == excluded
    assert tests['result_inputs_unchanged_during_test_run']
    current_inputs = {name: value for name, value in snapshot.items()
                      if name.startswith('results/') and name not in excluded}
    assert tests['tested_result_inputs_sha256'] == current_inputs
    required = ARTIFACTS+PROOFS+(OLD, TESTS, tests['log'], 'README.md', 'docs/experiments.md')
    assert set(required) <= set(snapshot)
    inventory = {str(path.relative_to(ROOT)) for path in previous.repository_files()
                 if str(path.relative_to(ROOT)) not in (AUDIT, OUTPUT)}
    assert inventory == set(snapshot), 'Audited inventory changed'
    for name, expected in snapshot.items():
        assert digest(name) == expected, ('stale audit', name)
    validations = check_packages()
    proofs = set(old['proof_documents_sha256']) | set(PROOFS)
    artifacts = set(old['artifacts_sha256']) | set(ARTIFACTS) | {
        OLD, 'results/threshold_repository_audit.json',
        'results/threshold_checkpoint_tests.log', 'results/threshold_checkpoint_test_summary.json'}
    report = {
        'status': 'spatial_reset_checkpoint_verified',
        'verified_at_utc': datetime.now(timezone.utc).isoformat(),
        'scope': 'Research checkpoint. The continuing Lychrel exploration goal remains active.',
        **{key: audit[key] for key in ('current_implementation_sha256', 'auxiliary_sources_sha256', 'configuration_sha256')},
        'full_test_suite': {key: value for key, value in tests.items() if key not in (
            'status', 'tested_implementation_sha256', 'auxiliary_sources_sha256',
            'tested_result_inputs_sha256', 'source_files_unchanged_during_test_run')},
        'test_summary': TESTS, 'test_summary_sha256': digest(TESTS),
        'tested_implementation_matches_current': True,
        'tested_result_inputs_match_current': True,
        'tested_result_input_count': len(current_inputs),
        'audited_input_bytes_rechecked_at_assembly': len(snapshot),
        'audited_inventory_matches_current': True,
        'audited_non_overview_inputs_sha256': {
            name: value for name, value in snapshot.items()
            if name not in ('README.md', 'docs/experiments.md')},
        'proof_documents_sha256': {name: digest(name) for name in sorted(proofs)},
        'overview_documents_sha256': {name: digest(name) for name in ('README.md', 'docs/experiments.md')},
        'artifacts_sha256': {name: digest(name) for name in sorted(artifacts)},
        'repository_audit': AUDIT, 'repository_audit_sha256': digest(AUDIT),
        'verification_script': 'scripts/audit_spatial_reset_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_spatial_reset_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validations,
        'proved_results': [
            'For stationary-positive odd b>=51 with two critical sites and v2(b+5)=2, Pre^2(P_(0,2)) is empty. Only the second-site length-one selection remains a possible nonstationary last intermediate in a fourth avoiding chain.',
            'The enlarged critical-A window excludes all length-two depth-two and length-one depth-three stacks when every normalized pending value equals R=(7m+3)/4, with every carry bit free and no upper bound on the base.',
            'The base-122 normalized paired-label transducer has exact finite and infinite raw carry path lifting. Temporal graph conclusions retain every inner exceptional column.',
            'Complete normalized graphs exclude coordinatewise eventually periodic exteriors of periods 1 through 9, 11 and 12 for every hypothetical infinite base-122 broad orbit from a finite seed. Period ten remains unclassified.',
        ],
        'failed_routes_and_limits': [
            'The two-row odd reset is proved; the third-row reset is still unproved. Nineteen matching finite frontiers do not establish a uniform four-step exclusion.',
            'Normalized spatial paths remain necessary prefix conditions and do not imply finite-center closure or an ordinary Lychrel example.',
            'The new period-ten exploration reached its explicit resource cap. Larger-period or aperiodic exterior exclusion is not inferred from completed finite graphs.',
        ],
        'remaining_questions': [
            'Control the third normalized inverse row after the first critical site.',
            'Use the lossless base-122 quotient to analyze the unresolved period-ten case and unbounded temporal behavior, with finite-center compatibility kept explicit.',
        ],
        'git_diff_check_passed': audit['git_diff_check_passed'], 'errors': audit['errors'],
        'count_scope': 'Assembly rejects stale bytes or inventories. The independent final verifier rehashes every manifest binding, including the complete audited input snapshot, and checks the current file inventory. The two overviews occur only in their dedicated map so that a later checkpoint can explicitly revise them.',
    }
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'manifest': OUTPUT, 'tests': tests['tests_passed'],
                      'python_sources': len(audit['current_implementation_sha256']),
                      'proof_documents': len(proofs), 'artifacts': len(artifacts)}))


if __name__ == '__main__':
    main()


