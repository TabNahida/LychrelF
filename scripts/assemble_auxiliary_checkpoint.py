"""Bind the auxiliary-map proofs only after regression and a fresh byte audit."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path

from audit_auxiliary_checkpoint import previous, NEW_ARTIFACTS

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/center_padding_checkpoint_verification.json'
OLD_SHA = 'd16b0745cce38d2dfbd1b7d871aa47380bc08061bb2de1f874d6f41889623e62'
AUDIT = 'results/auxiliary_repository_audit.json'
TESTS = 'results/auxiliary_checkpoint_test_summary.json'
OUTPUT = 'results/auxiliary_checkpoint_verification.json'
PROOFS = ('docs/auxiliary-even-stationarity.md', 'docs/auxiliary-stationary-rays.md',
          'docs/auxiliary-growth-returns.md', 'docs/auxiliary-image-restrictions.md',
          'docs/quaternary-auxiliary-embedding-obstruction.md')
ARTIFACTS = tuple('results/'+name for name in NEW_ARTIFACTS)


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
    validations = {}
    for package in ('auxiliary_even_stationarity', 'auxiliary_stationary_rays',
                    'auxiliary_growth_returns'):
        filename = 'results/'+package+'_certificate.json.gz'
        certificate = read(filename)
        validation = read('results/'+package+'_validation.json')
        assert validation['status'] == package+'_independently_verified'
        assert validation['certificate'] == filename
        assert validation['certificate_sha256'] == digest(filename)
        for data in (certificate, validation):
            assert data['checkpoint'] == OLD and data['checkpoint_sha256'] == OLD_SHA
            assert data['preserved_non_overview_bindings'] == 1127
            assert not data['ordinary_lychrel_existence_asserted']
        validations[package] = without_hashes(validation)
    odd = read('results/auxiliary_stationary_rays_certificate.json.gz')
    assert odd['all_odd_bases_classified']
    assert odd['all_finite_centers_two_branch_padding_identity']
    assert odd['arbitrary_center_one_pair_loss']
    assert not odd['source_domain_equivalence_asserted']
    even = read('results/auxiliary_even_stationarity_certificate.json.gz')
    assert even['all_even_bases_classified']
    assert not even['critical_tail_rays_used_as_arbitrary_center_buffers']
    growth = read('results/auxiliary_growth_returns_certificate.json.gz')
    assert growth['uniform_stationary_S_depth_bound_proved']
    assert growth['all_finite_width_S_growth_cycles_excluded']
    assert growth['longer_S_growth_returns_factor_six_map_returns']
    assert not growth['arbitrary_Q_orbit_termination_asserted']
    assert not growth['independent_second_census_of_all_nonedges']
    assert (growth['search_total_inputs'], growth['search_total_edges']) == (107868377, 6332)
    image = read('results/auxiliary_image_restrictions.json')
    assert image['base4_all_ones_infinite_Q_orbit_proved']
    assert image['all_positive_padding_counts_have_same_residual_language']
    assert image['residual_dfa_states'] == 793
    assert digest(image['residual_dfa_artifact']) == image['residual_dfa_artifact_sha256']
    assert not image['ordinary_lychrel_existence_asserted']
    obstruction = read('results/quaternary_auxiliary_embedding_obstruction.json')
    assert obstruction['all_finite_temporal_periods_excluded_for_fixed_head_all_twos_embedding']
    assert obstruction['every_temporally_periodic_necessary_P_ray_is_stationary']
    assert not obstruction['ordinary_lychrel_nonexistence_asserted']
    assert not obstruction['aperiodic_or_moving_head_architectures_excluded']
    validation = read('results/auxiliary_image_restrictions_validation.json')
    assert validation['status'] == 'independently_verified'
    assert validation['image_language']['complete_symbol_transitions_rebuilt'] == 29341
    assert validation['quaternary_embedding_obstruction']['all_period_inductive_class_closure_verified']
    for name, expected in validation['artifacts_sha256'].items():
        assert digest(name) == expected
    validations['auxiliary_image_and_quaternary_embedding'] = without_hashes(validation)
    return validations


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'auxiliary_repository_audit_passed'
    assert not audit['errors'] and audit['git_diff_check_passed']
    assert audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_center_padding_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 1127
    assert set(audit['new_artifacts_checked']) == {Path(name).name for name in ARTIFACTS}
    assert tests['status'] == 'full_suite_passed'
    assert tests['source_files_unchanged_during_test_run']
    assert tests['tested_implementation_sha256'] == audit['current_implementation_sha256']
    assert tests['auxiliary_sources_sha256'] == audit['auxiliary_sources_sha256']
    assert digest(tests['log']) == tests['log_sha256']
    snapshot = audit['audited_files_sha256']
    excluded_results = {AUDIT, OUTPUT, TESTS, tests['log']}
    assert set(tests['result_input_exclusions']) == excluded_results
    assert tests['result_inputs_unchanged_during_test_run']
    current_result_inputs = {name: value for name, value in snapshot.items()
                             if name.startswith('results/') and name not in excluded_results}
    assert tests['tested_result_inputs_sha256'] == current_result_inputs, 'Result inputs changed since the full regression'
    required = ARTIFACTS+PROOFS+(OLD, TESTS, tests['log'], 'README.md', 'docs/experiments.md')
    assert set(required) <= set(snapshot)
    inventory = {str(path.relative_to(ROOT)) for path in previous.repository_files()
                 if str(path.relative_to(ROOT)) not in (AUDIT, OUTPUT)}
    assert inventory == set(snapshot), ('audited inventory changed',
        sorted(inventory-set(snapshot)), sorted(set(snapshot)-inventory))
    for name, expected in snapshot.items():
        assert digest(name) == expected, ('stale audit', name)
    validations = check_packages()
    proofs = set(old['proof_documents_sha256']) | set(PROOFS)
    artifacts = set(old['artifacts_sha256']) | set(ARTIFACTS) | {
        OLD, 'results/center_padding_repository_audit.json',
        'results/center_padding_checkpoint_tests.log',
        'results/center_padding_checkpoint_test_summary.json'}
    report = {
        'status': 'auxiliary_checkpoint_verified',
        'verified_at_utc': datetime.now(timezone.utc).isoformat(),
        'scope': 'Research progress checkpoint. The continuing Lychrel exploration goal remains active.',
        **{key: audit[key] for key in ('current_implementation_sha256', 'auxiliary_sources_sha256', 'configuration_sha256')},
        'full_test_suite': {key: value for key, value in tests.items() if key not in (
            'status', 'tested_implementation_sha256', 'auxiliary_sources_sha256',
            'tested_result_inputs_sha256', 'source_files_unchanged_during_test_run')},
        'test_summary': TESTS, 'test_summary_sha256': digest(TESTS),
        'tested_implementation_matches_current': True,
        'tested_result_inputs_match_current': True,
        'tested_result_input_count': len(current_result_inputs),
        'audited_input_bytes_rechecked_at_assembly': len(snapshot),
        'audited_inventory_matches_current': True,
        'proof_documents_sha256': {name: digest(name) for name in sorted(proofs)},
        'overview_documents_sha256': {name: digest(name) for name in ('README.md', 'docs/experiments.md')},
        'artifacts_sha256': {name: digest(name) for name in sorted(artifacts)},
        'repository_audit': AUDIT, 'repository_audit_sha256': digest(AUDIT),
        'verification_script': 'scripts/audit_auxiliary_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_auxiliary_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validations,
        'proved_results': [
            'All odd-base stationary Q rays are classified by exclusion of 5 from signed powers of 2 modulo 2b+7. Every positive odd base has an exact two-branch padding law and an arbitrary-center one-pair-loss buffer.',
            'All even-base stationary Q rays are classified by the first signed target reached when doubling 10 modulo 2b+7: 1 gives a critical-tail escape, 3 an obstruction, and repetition without either a root cycle. Root cycles have exact conditional padding.',
            'For base19, if Q^t(C) has prefix S^k with S=(16,23,9) and t>=2, the source width is at least 6k. Every finite-width S growth cycle is excluded, and longer growth returns factor into six-map returns.',
            'An exact 793-state residual DFA recognizes base19 radial Q images after any positive number of S blocks; its language is independent of that number.',
            'In base4 the all-one words give an infinite Q orbit from seed (1,1). All these words are palindromes; this is an auxiliary witness, not an ordinary Lychrel number.',
            'Every finite-temporal-period necessary radial P ray in base4 is stationary at each position. No fixed finite head of any finite temporal period embeds the complementary all-twos center orbit into P.',
        ],
        'finite_evidence': [
            'Complete stationary controls cover 100 odd bases through 201 and 75 even bases through 150; the proofs use unrestricted arithmetic, not extrapolation from those censuses.',
            'The base19 search enumerated 107868377 radial inputs and recorded 6332 edges. Every edge was independently replayed; a second full census of all nonedges was not performed.',
            'The independent image checker reconstructs 29341 DFA transitions, counts through width 33, 138835 literal sources and 29129 radial targets. The quaternary checker reconstructs five closed classes and 56 local edges.',
        ],
        'failed_routes_and_limits': [
            'The previous open longer-S-return bypass is now excluded in this particular system. Wider searches for S growth cycles cannot succeed.',
            'Auxiliary persistence does not establish a compatible outer head or palindrome avoidance. No new ordinary Lychrel number is proved.',
            'The base19 depth bound is not a universal Q termination theorem and does not exclude other growth words.',
            'The base4 obstruction leaves aperiodic exteriors, moving head lengths, and other auxiliary center orbits open.',
        ],
        'remaining_questions': [
            'Classify temporal Q structures and growth words outside the excluded base19 stationary family.',
            'Study exact boundary embeddings in other positive odd bases, with both center overflow branches retained.',
            'Investigate moving or aperiodic base4 heads or different auxiliary center orbits, rather than the excluded periodic fixed-head all-twos architecture.',
            'Require a fixed finite seed, valid continuing domains, and palindrome avoidance in any ordinary Lychrel construction.',
        ],
        'git_diff_check_passed': audit['git_diff_check_passed'],
        'errors': audit['errors'],
        'count_scope': 'Assembly rejects stale input bytes or inventories; the final independent verifier rehashes every manifest binding.',
    }
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'manifest': OUTPUT, 'tests': tests['tests_passed'],
                      'python_sources': len(audit['current_implementation_sha256']),
                      'proof_documents': len(proofs), 'artifacts': len(artifacts)}))


if __name__ == '__main__':
    main()
