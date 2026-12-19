"""Bind closure and growth proofs after regression and a fresh byte audit."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path

from audit_closure_checkpoint import previous, NEW_ARTIFACTS, PACKAGES

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/rigidity_checkpoint_verification.json'
OLD_SHA = '7b7c56b30e906365ada7fe64fa5b09a3396b37a4327a355915a6d30965230273'
AUDIT = 'results/closure_repository_audit.json'
TESTS = 'results/closure_checkpoint_test_summary.json'
OUTPUT = 'results/closure_checkpoint_verification.json'
PROOFS = ('docs/critical-odd-growth.md', 'docs/quaternary-period-exclusions.md',
          'docs/quaternary-temporal-limits.md')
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
    for package in PACKAGES:
        filename = 'results/'+package+'_certificate.json.gz'
        certificate = read(filename)
        validation = read('results/'+package+'_validation.json')
        assert validation['status'] == package+'_independently_verified'
        assert validation['certificate'] == filename
        assert validation['certificate_sha256'] == digest(filename)
        ordinary_flag = ('ordinary_lychrel_existence_or_nonexistence_asserted'
                         if package == 'quaternary_temporal_limits' else 'ordinary_lychrel_existence_asserted')
        for data in (certificate, validation):
            assert data['checkpoint'] == OLD and data['checkpoint_sha256'] == OLD_SHA
            assert data['preserved_non_overview_bindings'] == 1248
            assert data[ordinary_flag] is False
        validations[package] = without_hashes(validation)
    odd = read('results/critical_odd_growth_certificate.json.gz')
    assert [row['base'] for row in odd['bases']] == [51, 65, 75, 113, 141, 147, 173, 185]
    assert [row['maximum_entry_delay'] for row in odd['bases']] == [6, 2, 2, 2, 2, 2, 2, 2]
    assert [row['minimum_initial_width_for_positive_depth'] for row in odd['bases']] == [71, 136, 104, 116, 272, 84, 176, 168]
    assert sum(len(row['nodes']) for row in odd['bases']) == 4800
    assert all(row['all_finite_width_S_growth_cycles_excluded'] for row in odd['bases'])
    assert odd['mixed_block_count_growth_cycles_excluded']
    assert not odd['arbitrary_Q_orbit_termination_asserted']
    assert not odd['all_critical_odd_bases_without_base_bound_asserted']
    assert not odd['finite_prefix_paths_used_as_actual_orbits']
    periods = read('results/quaternary_period_exclusions_certificate.json.gz')
    assert periods['excluded_least_normalized_periods'] == [2, 3]
    assert periods['all_width_period_two_and_three_exclusions_proved']
    assert not periods['all_temporal_periods_excluded']
    assert not periods['every_infinite_orbit_enters_two_map_growth_language_asserted']
    assert [(row['period'], row['state_count'], row['transition_count'], row['complement_accepting_center_labels'])
            for row in periods['periods']] == [(2, 2866, 3586, 0), (3, 54836, 65850, 0)]
    limits = read('results/quaternary_temporal_limits_certificate.json.gz')
    assert limits['every_infinite_P_orbit_has_coordinatewise_stationary_limit']
    assert limits['aperiodic_temporal_orbits_covered']
    assert limits['bounded_heads_excluded_for_all_infinite_complementary_Q_orbits']
    assert limits['infinitely_many_unbounded_embedding_times_already_excluded']
    assert not limits['uniform_global_stabilization_time_asserted']
    assert not limits['unbounded_head_lengths_excluded']
    assert not limits['infinite_finite_P_seed_existence_asserted']
    assert not limits['every_admissible_ray_realized_by_a_finite_seed_asserted']
    assert not limits['finite_prefix_controls_used_as_unbounded_proof']
    return validations


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'closure_repository_audit_passed'
    assert not audit['errors'] and audit['git_diff_check_passed']
    assert audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_rigidity_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 1248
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
        OLD, 'results/rigidity_repository_audit.json',
        'results/rigidity_checkpoint_tests.log',
        'results/rigidity_checkpoint_test_summary.json'}
    report = {
        'status': 'closure_checkpoint_verified',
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
        'verification_script': 'scripts/audit_closure_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_closure_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validations,
        'proved_results': [
            'In bases 51,65,75,113,141,147,173,185, positive stationary S depth k from initial width n requires n>=K+(2L-R)*(k-1). Exact compressed language closure and finite central preimages establish all-width delayed stripping and exclude all finite-center stationary growth cycles, including mixed block counts.',
            'Together with frozen base-five and noncritical results, this excludes stationary S growth cycles in all 58 odd bases through 201 that admit a stationary Q root word; no base-unbounded critical theorem is claimed.',
            'For every finite retained-width base-four source, radial(Q^4(C))=(2)^2 radial(C) and radial(Q^6(C))=(2)^3 radial(C) each imply radial(Q^2(C))=(2) radial(C), with all domains checked. Thus least normalized periods two and three are impossible.',
            'Every infinite finite-seed base-four P orbit stabilizes at each fixed radial depth, without temporal periodicity. Its necessary limiting ray follows R--2-->E--1-->F, F--3-->F, F--4-->R, so it contains no consecutive fours.',
            'No infinite P orbit can have uniformly bounded radial heads followed by unbounded blocks of fours at unbounded selected times. This excludes bounded-head complementary embeddings of every infinite base-four Q orbit, including aperiodic heads and embeddings at infinitely many times only.',
        ],
        'finite_evidence': [
            'All eight critical odd backward basins and boundary languages are represented by 4800 saved DAG nodes and rebuilt independently with forward column arithmetic. Base51 has 19243600969728 width71 boundary sources but no width70 predecessor; seven other boundaries are already empty one digit below 2L.',
            'Complete four-Q and six-Q products have respectively 2866 states/3586 edges and 54836 states/65850 edges; every exact even/odd central closure is checked. Direct literal controls compare 30812 radial sources per period through width10.',
            'The temporal-limit checker reconstructs all 56 local edges in five classes, exact loop-class transitions, and the three live limit classes. Separate complete prefix controls cover 19607 vertices and 23811 edges across radii one through five.',
        ],
        'failed_routes_and_limits': [
            'A width71 base51 source reaches S after six maps, disproving the earlier 72-digits-per-block bound. A one-digit source8 lasts216 Q maps before failure, disproving a proposed100-map short-center cutoff. The proof uses empty inverse boundary languages instead of rapid termination.',
            'Quaternary normalized prefix overapproximations contain nontrivial cycles, so they do not prove period collapse. The period4 product scout stopped before exhaustion at1000060 states; it proves no exclusion. Modulo15 gives only a constant residue along cycles.',
            'A producer-only critical-odd scout through1001 suggests further cases and a delay3 exception in base767; it is outside the independently certified eight-base theorem.',
            'Coordinatewise P stabilization supplies no common stabilization time for the entire growing word and does not prove finite-seed realization of every allowed limiting ray. Unbounded moving heads and different embeddings remain open.',
            'No new ordinary Lychrel existence or nonexistence theorem, universal Q/P termination theorem, or novelty claim is made.',
        ],
        'remaining_questions': [
            'Find a base-unbounded critical odd invariant or certify additional language closures, including the base767 exception, while preserving exact finite-center boundaries.',
            'Exclude normalized base-four periods at least four by a stronger invariant, or produce a genuine finite-center cycle; capped necessary graphs do not decide this.',
            'Study nonstationary Q structures in bases compatible with a Q-to-P head, or an encoding outside the bounded-head complementary obstruction.',
            'An ordinary Lychrel construction still requires one fixed finite seed, valid source domains at every step, and ordinary palindrome avoidance.',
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
