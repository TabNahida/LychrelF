"""Freeze radial-buffer research after regression and a fresh byte audit."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path
from audit_radial_checkpoint import previous

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/even_core_checkpoint_verification.json'
OLD_SHA = 'f0aba0f28fafe3c203de7f72b7cd9360e683ca54aa65e53a78fcb56862ec18e5'
AUDIT = 'results/radial_repository_audit.json'
TESTS = 'results/radial_checkpoint_test_summary.json'
OUTPUT = 'results/radial_checkpoint_verification.json'
PROOFS = ('docs/stationary-base-family.md', 'docs/temporal-plateau-buffers.md',
          'docs/quaternary-buffer-fronts.md')
PACKAGES = ('stationary_base_family', 'temporal_plateau_buffers', 'quaternary_buffer_fronts')
ARTIFACTS = tuple('results/'+package+suffix for package in PACKAGES
                  for suffix in ('_certificate.json.gz', '_validation.json'))
VALIDATOR_STATUSES = (
    'stationary_base_family_independently_verified', 'passed',
    'quaternary_buffer_family_termination_independently_verified',
)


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


def check_packages():
    """Check proof scopes as well as independently reconstructed certificates."""
    validation = {}
    for package, status in zip(PACKAGES, VALIDATOR_STATUSES):
        name = 'results/'+package+'_validation.json'
        result = read(name)
        assert result['status'] == status
        assert result['preserved_non_overview_bindings'] == 1040
        validation[name] = without_hashes(result)
        certificate = read('results/'+package+'_certificate.json.gz')
        assert certificate['schema'] == package.replace('_', '-')+'-v1'
        assert not certificate['ordinary_lychrel_existence_asserted']
        if package != 'quaternary_buffer_fronts':
            for data in (certificate, result):
                assert not data['one_fixed_finite_seed_infinite_survival_asserted']
                assert not data['ordinary_lychrel_existence_asserted']
    stationary = read('results/stationary_base_family_certificate.json.gz')
    assert stationary['all_bases_congruent_to_four_modulo_six']
    assert stationary['base_parameter'] == 'b=6n+4, n>=0 integer'
    assert stationary['arbitrary_finite_centers_and_digit_splits']
    assert stationary['prefix_pairs_lost_per_map'] == 1
    assert stationary['exact_constructed_pattern_period_formula'] == 'ord_D(-2)-1'
    assert stationary['order_modulus_formula'] == '(2b+7)/gcd((2b+13)/3,2b+7)'
    assert not stationary['complete_base_classification_asserted']
    assert not stationary['shortest_unrestricted_root_return_asserted']
    temporal = read('results/temporal_plateau_buffers_certificate.json.gz')
    assert temporal['base'] == 6 and temporal['temporal_period'] == 3
    assert temporal['radial_period'] == 24 and temporal['losses'] == [2, 2, 3]
    assert temporal['two_phase_obstruction']['complete']
    assert not temporal['two_phase_obstruction']['cyclic_vertices']
    assert temporal['seven_pairs_per_three_maps']
    assert temporal['arbitrary_finite_center_allowed']
    assert temporal['unbounded_finite_plateau_proved']
    assert not temporal['higher_period_diagnostics_used_as_proof']
    for phase, row in enumerate(temporal['buffer_graphs']):
        assert row['temporal_phase'] == phase
        assert row['input_pattern'][0] <= 4
        assert row['prefix_pairs_lost_per_map'] == temporal['losses'][phase]
        assert row['maximum_pairs_after_incorrect_output']+1 == temporal['losses'][phase]
    fronts = read('results/quaternary_buffer_fronts_certificate.json.gz')
    assert fronts['base'] == 4 and fronts['stationary_pattern'] == [2, 1, 4]
    assert fronts['front_graph']['complete'] and fronts['terminal_graph']['complete']
    assert fronts['front_graph']['maximum_zero_decrease_path'] == 2
    assert fronts['terminal_graph']['maximum_successful_maps'] == 1
    assert fronts['upper_bound'] == {
        'minimum_repetitions': 7, 'slope': 9, 'intercept': -10,
        'after_initialization_prefix': [3, -21], 'after_initialization_width': [6, 53],
        'width_minus_twice_prefix': 95, 'further_maps_bound': '3*p+1'}
    assert fronts['lower_bound'] == {'slope': 3, 'uses_frozen_stationary_buffer_theorem': True}
    assert fronts['every_explicit_family_seed_eventually_exits']
    assert not fronts['every_finite_quaternary_plateau_terminates_asserted']
    assert not fronts['exact_lifetime_formula_asserted']
    front_validation = validation['results/quaternary_buffer_fronts_validation.json']
    assert front_validation['lifetime_upper_bound_for_k_at_least_7'] == '9*k-10'
    assert front_validation['all_explicit_family_seeds_eventually_exit']
    assert not front_validation['all_finite_quaternary_plateaus_classified']
    return validation


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'radial_repository_audit_passed' and not audit['errors']
    assert audit['git_diff_check_passed'] and audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_even_core_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 1040
    assert set(audit['new_artifacts_checked']) == {Path(name).name for name in ARTIFACTS}
    assert tests['status'] == 'full_suite_passed' and tests['source_files_unchanged_during_test_run']
    assert tests['tested_implementation_sha256'] == audit['current_implementation_sha256']
    assert tests['auxiliary_sources_sha256'] == audit['auxiliary_sources_sha256']
    assert digest(tests['log']) == tests['log_sha256']

    snapshot = audit['audited_files_sha256']
    required = PROOFS+ARTIFACTS+(OLD, TESTS, tests['log'], 'README.md', 'docs/experiments.md')
    assert set(required) <= set(snapshot)
    inventory = {str(path.relative_to(ROOT)) for path in previous.repository_files()
                 if str(path.relative_to(ROOT)) not in (AUDIT, OUTPUT)}
    assert inventory == set(snapshot), ('audited inventory changed',
        sorted(inventory-set(snapshot)), sorted(set(snapshot)-inventory))
    for name, expected in snapshot.items():
        assert digest(name) == expected, ('stale audit', name)
    validation = check_packages()

    proofs = set(old['proof_documents_sha256']) | set(PROOFS)
    artifacts = set(old['artifacts_sha256']) | set(ARTIFACTS) | {
        OLD, 'results/even_core_repository_audit.json', 'results/even_core_checkpoint_tests.log',
        'results/even_core_checkpoint_test_summary.json'}
    report = {
        'status': 'radial_checkpoint_verified',
        'verified_at_utc': datetime.now(timezone.utc).isoformat(),
        'scope': 'Research progress checkpoint. The continuing Lychrel exploration goal remains active.',
        **{key: audit[key] for key in ('current_implementation_sha256', 'auxiliary_sources_sha256', 'configuration_sha256')},
        'full_test_suite': {key: value for key, value in tests.items() if key not in (
            'status', 'tested_implementation_sha256', 'auxiliary_sources_sha256', 'source_files_unchanged_during_test_run')},
        'test_summary': TESTS, 'test_summary_sha256': digest(TESTS),
        'tested_implementation_matches_current': True,
        'audited_input_bytes_rechecked_at_assembly': len(snapshot),
        'audited_inventory_matches_current': True,
        'proof_documents_sha256': {name: digest(name) for name in sorted(proofs)},
        'overview_documents_sha256': {name: digest(name) for name in ('README.md', 'docs/experiments.md')},
        'artifacts_sha256': {name: digest(name) for name in sorted(artifacts)},
        'repository_audit': AUDIT, 'repository_audit_sha256': digest(AUDIT),
        'verification_script': 'scripts/audit_radial_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_radial_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validation,
        'proved_results': [
            'Every base b congruent to four modulo six has an explicit periodic stationary radial buffer. K matching outer pair sums guarantee at least K defined compressed plateau maps, with arbitrary digit splits and finite centers. The construction is a permutation on (2b+4)/3 carry states. Its root period is ord_D(-2)-1, with D=(2b+7)/3 when b is sixteen modulo eighteen and D=2b+7 otherwise. This is a sufficient infinite base family, not a classification of all positive bases.',
            'Base six has a three-phase radial buffer, each phase of radial period twenty-four. One map retains all but at most two, two, and three known pairs in the three successive phases. Thus seven r matching pairs guarantee at least three r plateau maps. The complete temporal-period-two composition graph is acyclic, and the previous stationary graph is acyclic, so three is the first possible temporal period in this ray architecture.',
            'Every explicit quaternary word V_k=(001)^k 2 (312)^k eventually exits the last-digit-one plateau. For k at least seven, its lifetime lies between 3k and 9k-10. Exact stationary padding transports one finite initialization, and a complete four-pair defect graph controls the inward boundary. This family has unbounded finite durations but supplies no infinite finite-seed plateau.',
        ],
        'conceptual_review': 'The all-base family uses symbolic interval and permutation proofs, not extrapolation from the numerical census. Temporal buffers use complete unrestricted-output graphs and bounded continuation after an incorrect output, retaining finite-center compatibility. The quaternary front argument retains both carry state and last output in periodic boundary profiles, covers every prefix length and a disjoint four-pair defect, and uses a separate actual-root graph at prefix length zero.',
        'failed_routes_and_limits': [
            'The progression b=4 modulo six is sufficient but not necessary: bases twelve and eighteen already admit stationary buffers. Neither an all-base classification nor exclusion of all odd bases follows.',
            'Arbitrarily long finite plateaus change the starting word with the requested duration. None of the three packages proves infinite survival of one finite seed or a new ordinary Lychrel family.',
            'The quaternary termination theorem concerns the displayed explicit family. All-width quaternary plateau termination remains open, and exiting this partial map is not ordinary palindrome detection.',
            'Higher temporal-period and longer defect-context state caps are incomplete diagnostics, never emptiness certificates. Observed lifetime fits are not used in any all-index conclusion.',
        ],
        'remaining_questions': [
            'Classify additional stationary-buffer bases outside the proven progression and identify their arithmetic carry mechanisms.',
            'Find a finite-center invariant for the three-phase base-six buffer that either forces eventual exit for each finite seed or supports an actual infinite orbit.',
            'Extend the quaternary defect method beyond the displayed stationary family, including variable critical runs and multiple interacting defects.',
            'Connect any indefinitely surviving core structure to an admissible nonpalindromic outer architecture before asserting an ordinary Lychrel construction.',
            'Continue the independent binary arbitrary-gap reinjection, primitive-period, and arithmetic suffix questions.',
        ],
        'git_diff_check_passed': audit['git_diff_check_passed'], 'errors': audit['errors'],
        'count_scope': 'Assembly rejects stale input bytes or inventories. Final independent rehash verifies every resulting manifest binding.',
    }
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'manifest': OUTPUT, 'tests': tests['tests_passed'],
                      'python_sources': len(audit['current_implementation_sha256']),
                      'proof_documents': len(proofs), 'artifacts': len(artifacts)}))


if __name__ == '__main__':
    main()
