"""Freeze finite-center research after regression and a fresh byte audit."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path
from audit_center_checkpoint import previous

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/radial_checkpoint_verification.json'
OLD_SHA = '1363f8e2cb4f50c86231f18a652fef903e4bab55baff5f2fb8620a7505d7903c'
AUDIT = 'results/center_repository_audit.json'
TESTS = 'results/center_checkpoint_test_summary.json'
OUTPUT = 'results/center_checkpoint_verification.json'
PACKAGES = ('eventual_temporal_buffers', 'stationary_arithmetic_classification',
            'quaternary_core_embedding', 'senary_center_dynamics')
PROOFS = tuple('docs/'+package.replace('_', '-')+'.md' for package in PACKAGES)
ARTIFACTS = tuple('results/'+package+suffix for package in PACKAGES
                  for suffix in ('_certificate.json.gz', '_validation.json'))
VALIDATOR_STATUSES = tuple(package+'_independently_verified' for package in PACKAGES)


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
    """Bind independently checked packages and reject unsupported scope changes."""
    validation = {}
    for package, status in zip(PACKAGES, VALIDATOR_STATUSES):
        name = 'results/'+package+'_validation.json'
        result = read(name)
        certificate_name = 'results/'+package+'_certificate.json.gz'
        certificate = read(certificate_name)
        assert result['status'] == status
        assert result['certificate'] == certificate_name
        assert result['certificate_sha256'] == digest(certificate_name)
        assert certificate['schema'] == package.replace('_', '-')+'-v1'
        for data in (certificate, result):
            assert data['preserved_non_overview_bindings'] == 1068
            assert not data['ordinary_lychrel_existence_asserted']
            assert not data['one_fixed_finite_seed_infinite_survival_asserted']
            assert data['checkpoint'] == OLD and data['checkpoint_sha256'] == OLD_SHA
        validation[name] = without_hashes(result)
    eventual = read('results/eventual_temporal_buffers_certificate.json.gz')
    assert eventual['new_unbounded_finite_plateau_bases'] == [19, 24, 25, 26, 29, 35]
    assert eventual['odd_bases_with_unbounded_finite_plateaus'] == [19, 25, 29, 35]
    assert eventual['temporal_period'] == 2
    assert eventual['arbitrary_finite_centers_and_digit_splits']
    assert eventual['temporal_period_one_excluded_in_new_bases']
    assert not eventual['all_odd_base_core_termination_asserted']
    assert len(eventual['complete_two_phase_graphs']) == 34
    assert all(graph['complete'] for graph in eventual['complete_two_phase_graphs'])
    assert len(eventual['buffer_graphs']) == 12
    assert eventual['base19_growth_return_restriction']['map_period_divisible_by'] == 18
    assert eventual['base19_growth_return_restriction']['necessary_only']
    assert not eventual['base19_center_probe']['all_tail_counts_asserted']
    eventual_check = validation['results/eventual_temporal_buffers_validation.json']
    assert eventual_check['finite_controls']['one_step_split_and_center_controls'] == 7296
    assert eventual_check['base19_center_probe']['radial_centers_checked'] == 78793
    assert eventual_check['base19_center_probe']['independent_literal_replay_performed']
    stationary = read('results/stationary_arithmetic_classification_certificate.json.gz')
    assert stationary['all_odd_bases_stationary_ray_excluded']
    assert stationary['even_stationary_ray_iff_three_not_signed_power_two']
    assert stationary['classification_modulus_formula'] == '2b+7'
    assert stationary['all_positive_even_bases_have_robust_buffers']
    assert stationary['arbitrary_finite_centers_and_digit_splits']
    assert stationary['prefix_pairs_lost_per_map'] == 1
    assert stationary['complete_stationary_transducer_classification_asserted']
    assert not stationary['all_plateau_mechanisms_classified']
    assert len(stationary['live_state_cells']) == 128
    assert len(stationary['even_transition_cells']) == 24
    assert [graph['base'] for graph in stationary['fixed_graphs']] == list(range(2, 97))
    stationary_check = validation['results/stationary_arithmetic_classification_validation.json']
    symbolic = stationary_check['symbolic_verification']
    assert symbolic['live_state_classification']['rational_witnesses_checked'] == 188
    assert symbolic['even_edge_existence']['integer_rounding_cuts_checked'] == 201
    assert symbolic['even_edge_existence']['rational_witnesses_checked'] == 204
    assert not symbolic['modular_identities']['finite_parameter_cutoff_used']
    assert stationary_check['finite_controls']['guaranteed_maps_replayed'] == 1022
    embedding = read('results/quaternary_core_embedding_certificate.json.gz')
    assert embedding['wrappers']['short'] == '113 X 01'
    assert embedding['lifetime_bounds'] == {
        'successful_core_maps': 'T', 'minimum_additional_plateau_maps': 1,
        'maximum_additional_plateau_maps': 5, 'central_failure_additional_maps': 2,
        'initial_failure_T_zero_included': True}
    assert all(embedding['indefinite_survival_equivalence'].values())
    assert not embedding['universal_plateau_termination_asserted']
    assert not embedding['uniform_C_wrapper_overhead_asserted']
    embedding_check = validation['results/quaternary_core_embedding_validation.json']
    assert embedding_check['short_graph']['states'] == 15
    assert embedding_check['short_graph']['edges'] == 32
    assert embedding_check['orbit_controls']['full_lifetimes_replayed'] == 10922
    senary = read('results/senary_center_dynamics_certificate.json.gz')
    assert senary['all_finite_center_widths_including_zero']
    assert senary['all_legal_exterior_digit_splits'] and senary['two_branch_identity_proved']
    assert senary['growth_cycle_sufficient_for_infinite_compressed_plateau']
    for key in ('growth_cycle_found', 'canonical_family_termination_proved',
                'failed_abstractions_used_as_proof'):
        assert not senary[key]
    senary_check = validation['results/senary_center_dynamics_validation.json']
    assert senary_check['growth_search']['all_declared_results_replayed']
    assert senary_check['growth_search']['replayed_inputs'] == 74667
    assert senary_check['padding_controls']['all_replayed_independently']
    assert senary_check['padding_controls']['exhaustive_cases'] == 167961
    return validation


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'center_repository_audit_passed' and not audit['errors']
    assert audit['git_diff_check_passed'] and audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_radial_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 1068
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
        OLD, 'results/radial_repository_audit.json', 'results/radial_checkpoint_tests.log',
        'results/radial_checkpoint_test_summary.json'}
    report = {
        'status': 'center_checkpoint_verified',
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
        'verification_script': 'scripts/audit_center_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_center_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validation,
        'proved_results': [
            'Stationary radial carry rays are completely classified for every integer base b>=2: no odd base admits one; an even base admits one exactly when three is not a signed power of two modulo 2b+7. Each even base satisfying the criterion has a robust one-pair-loss buffer with arbitrary finite center. New sufficient infinite progressions are b=12 modulo 62 and b=18 modulo 86.',
            'Bases 19,24,25,26,29,35 have two-phase eventual radial buffers with finite heads and periodic tails. All centers and legal digit splits are allowed; losses are respectively (1,2),(1,1),(2,1),(1,1),(2,2),(2,2). This proves unbounded finite plateau durations in four odd bases, despite the stationary obstruction. Temporal period two is minimal in this ray architecture for all six new bases.',
            'The quaternary wrapper Q0(X)=113 X 01 embeds the raw core F exactly into the compressed plateau P. If F has finite lifetime T, the wrapped plateau has lifetime between T+1 and T+5; central-domain failure gives exactly T+2. Existence of an infinite finite-seed plateau is equivalent to existence of an infinite finite-seed raw or normalized core orbit. No existence or termination is inferred.',
            'Each base-six temporal block admits an exact all-center padding identity including the inner-overflow branch. Overflow modifies only its last output pair sum from six to seven and inserts one leading center unit. A directed finite-center cycle of verified 48-map one-block growth edges would suffice for one finite-seed infinite plateau. Two complete four-pair prefix graphs separately prove at most three further successful maps from their specified prefixes.',
            'A base-nineteen growth return preserving the phase head and finite radial center and adding q tail triples requires q divisible by three and even source value. Its map period must be divisible by eighteen. This arithmetic filter is necessary only.',
        ],
        'conceptual_review': 'The stationary classification uses all-parameter interval bounds and modular orbit order, including trap and exceptional shortcut cases. Eventual-ray graphs retain finite heads and all incorrect outputs; continuation ranks justify finite-center loss. Exact block algebra and fixed-flank graphs handle actual finite centers without promoting a necessary graph path to an actual orbit. Bounded searches are recorded separately from universal results.',
        'failed_routes_and_limits': [
            'Arbitrarily long finite plateaus require changing the starting word. No package proves infinite survival of one fixed finite seed or a new ordinary Lychrel family.',
            'A quaternary wrapper can retain the entire raw-core problem in its finite center. The embedding is a reduction, not a new termination argument.',
            'Base-six moving-defect abstractions lose required context when a defect moves inward; capped or incomplete closures are not termination certificates. The exhaustive 48-map growth query through center width eight finds no edges and gives no all-width exclusion.',
            'The base-nineteen six-map query checks 78793 radial centers at exactly two input tail copies and finds eight changing-center transitions. It does not prove the same transitions at arbitrary tail counts or exclude longer growing returns.',
            'The stationary classification concerns one precise ray architecture. It neither excludes temporal rays in odd bases nor classifies ordinary reverse-and-add trajectories.',
        ],
        'remaining_questions': [
            'Search for actual finite-center growth cycles using the exact base-six padding identity and modular filters, including longer return periods and wider centers.',
            'Derive an all-tail-count center transition law for the eventual base-nineteen rays before treating fixed-count growth transitions as repeatable.',
            'Use the complete stationary modular classification to study the distribution of positive bases and construct additional temporal-ray families.',
            'Resolve the embedded quaternary raw-core persistence problem, rather than assuming an exterior stationary buffer removes it.',
            'Connect any indefinitely surviving core structure to an admissible nonpalindromic outer architecture before asserting an ordinary Lychrel construction.',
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
