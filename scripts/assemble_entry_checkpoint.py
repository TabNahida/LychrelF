"""Bind uniform odd finite-center entry and base-122 recurrent branch constraints."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path

from audit_entry_checkpoint import previous, NEW_ARTIFACTS, PACKAGES

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/ancestry_checkpoint_verification.json'
OLD_SHA = '0d8aa378323b3cd5f47762c8a2a0854c0653da2178a663cf9d7feb7c6ea40aed'
AUDIT = 'results/entry_repository_audit.json'
TESTS = 'results/entry_checkpoint_test_summary.json'
OUTPUT = 'results/entry_checkpoint_verification.json'
PROOFS = ('docs/odd-finite-entry.md', 'docs/base122-rank-zero.md',
          'docs/base122-branch-runs.md')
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
    """Require matching independent reports and exact theorem hypotheses."""
    validations, certificates = {}, {}
    for package in PACKAGES:
        filename = 'results/'+package+'_certificate.json.gz'
        certificate = read(filename)
        validation = read('results/'+package+'_validation.json')
        assert validation['status'] == package+'_independently_verified'
        assert validation['certificate'] == filename
        assert validation['certificate_sha256'] == digest(filename)
        for data in (certificate, validation):
            assert data['checkpoint'] == OLD and data['checkpoint_sha256'] == OLD_SHA
            assert data['preserved_non_overview_bindings'] == 3292
            for name, expected in data.get('source_hashes', {}).items():
                assert digest(name) == expected, (package, name)
        certificates[package] = certificate
        validations[package] = without_hashes(validation)

    odd, checked = certificates['odd_finite_entry'], validations['odd_finite_entry']
    assert odd['schema'] == 'odd-finite-entry-v1'
    assert odd['base_class'] == 'stationary-positive b=1 mod4 above5'
    assert odd['exact_width_2L_minus_1_basin_preimage_empty'] is True
    assert odd['all_defined_times_including_zero'] is True
    assert odd['depth_bound'] == 'max(0,1+floor((n-2L)/(2L-2)))'
    for data in (odd, checked):
        assert data['uniform_maximum_entry_delay'] == 2
        assert data['minimum_initial_width_for_positive_depth'] == '2L'
        assert data['mixed_stationary_growth_cycles_excluded'] is True
        assert data['arbitrary_Q_termination_asserted'] is False
    assert odd['ordinary_lychrel_existence_asserted'] is False
    assert odd['necessary_prefix_paths_asserted_realizable'] is False
    for field, expected in (('control_bases',390), ('critical_control_bases',52),
                            ('exact_empty_finite_boundaries',390),
                            ('saved_language_nodes',374170),
                            ('symbolic_center_embedding_cases',16),
                            ('exhaustive_local_legal_centers',3272)):
        assert checked[field] == expected
    assert checked['odd_basin_parity_counterexample_verified'] is True
    assert checked['uniform_width_decrease'] == '2L-2'

    rank, checked = certificates['base122_rank_zero'], validations['base122_rank_zero']
    assert rank['schema'] == 'base122-rank-zero-v1'
    for field, expected in (('minimum_width_for_projection',8),
                            ('infinite_rank_zero_eventual_component_vertices',404),
                            ('infinite_rank_zero_component_entry_maps',20),
                            ('eventual_maximum_consecutive_narrow_maps',7),
                            ('eventual_maximum_consecutive_broad_only_maps',10)):
        assert rank[field] == expected
    assert rank['graph_paths_asserted_realizable'] is False
    for data in (rank, checked):
        assert data['all_width_termination_asserted'] is False
        assert data['ordinary_lychrel_existence_asserted'] is False
    assert checked['sharp_seven_narrow_literal_trace_verified'] is True
    assert checked['new_producer_arithmetic_imported'] is False
    assert checked['necessary_prefix_quotient_only'] is True
    graph = rank['refined_graph']
    assert len(graph['words']) == 738
    assert len(graph['edges']) == 1247
    assert len(graph['labelled_endpoints']) == 3510
    assert list(map(len,graph['cyclic_components'])) == [404]
    assert len(graph['infinite_path_vertices']) == 720
    assert len(graph['expanded_prefix_paths']) == 6
    assert graph['maximum_first_entry_maps'] == 20

    runs, checked = certificates['base122_branch_runs'], validations['base122_branch_runs']
    assert runs['schema'] == 'base122-branch-runs-v1'
    assert runs['minimum_width_for_broad_only_bound'] == 4
    assert runs['maximum_consecutive_broad_only_maps_on_L'] == 10
    assert runs['maximum_consecutive_narrow_maps_on_L_rank_zero_width_at_least_eight'] == 26
    for field in ('narrow_bound_26_actual_sharpness_asserted',
                  'rank_zero_hypothesis_can_be_dropped',
                  'all_broad_orbits_terminate_asserted', 'ordinary_lychrel_existence_asserted'):
        assert runs[field] is False
    assert checked['broad_only_quotient'] == {'vertices':370, 'edges':492, 'maximum_run':10}
    assert checked['literal_maps_replayed'] == 248 and checked['literal_states_replayed'] == 251
    assert checked['sharp_broad_only_run'] == 10
    assert checked['rank_zero_narrow_witness_run'] == 24
    assert checked['rank_one_narrow_counterexample_run'] == 95
    assert checked['new_producer_arithmetic_imported'] is False
    return validations


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'entry_repository_audit_passed'
    assert not audit['errors'] and audit['git_diff_check_passed']
    assert audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_ancestry_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 3292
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
        OLD, 'results/ancestry_repository_audit.json',
        'results/ancestry_checkpoint_tests.log', 'results/ancestry_checkpoint_test_summary.json'}
    report = {
        'status': 'entry_checkpoint_verified',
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
        'verification_script': 'scripts/audit_entry_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_entry_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validations,
        'proved_results': [
            'In every stationary-positive odd base b=1 modulo 4 above five, the exact width-(2L-1) preimage of the complete necessary stationary basin is empty. Center reflection, the three-chain theorem, and either first-carry rigidity or parity give the uniform boundary obstruction.',
            'For those odd bases, initial width n and positive stationary depth k at any defined time satisfy n>=2L+(2L-2)(k-1). Actual entry takes at most two maps when it occurs; mixed positive stationary growth cycles are excluded.',
            'Every infinite base-122 L, rank-zero orbit of width at least eight projects into a finite 738-class graph and enters its unique 404-class cyclic component within twenty maps. Thereafter its consecutive branch runs are bounded by seven narrow maps and ten broad-only maps.',
            'Every base-122 L-source of width at least four has at most ten consecutive broad-only maps, a sharp actual bound. Rank-zero L-sources of width at least eight have at most twenty-six consecutive narrow maps before any eventual-region assumption.',
        ],
        'finite_evidence': [
            'The odd checker reconstructs all 390 favorable-base control basins through 2001, including 52 critical cases, and all 390 exact empty finite boundaries. It verifies 374170 saved language nodes, 16 unbounded center cases and 3272 legal local center embeddings.',
            'Both base-122 adaptive quotient graphs are independently reconstructed, including all carry-labelled endpoints, six refined adaptive expansions, source image frontiers, cyclic components and ranks. An actual finite center attains seven consecutive narrow maps inside the recurrent component.',
            'A separate 370-vertex,492-edge broad-only quotient is independently reconstructed. Three complete finite trajectories replay 248 maps: a sharp ten-step broad-only run, a twenty-four-step rank-zero narrow transient, and a ninety-five-step rank-one narrow counterexample.',
        ],
        'failed_routes_and_limits': [
            'The odd necessary basin itself is not uniformly even: a retained base-173 necessary chain has an odd full input word. The parity proof first reduces the target to the smaller first-preimage language by center reflection.',
            'The coarse base-122 graph has spurious broad-only cycles; refining only first symbols158 and159 removes them. Remaining mixed-branch graph cycles are not asserted realizable by one finite center.',
            'The twenty-six-step narrow bound requires rank zero; a rank-one L-source has95 initial narrow maps and150 broad maps in total. Static padding cannot be stripped through an arbitrary broad escape without verifying the inner domain.',
            'A bounded scout over89061 tails appended to the departure prefix observed maximum narrow run24. It does not exclude actual runs25 or26 at larger widths and is not a theorem premise.',
            'No universal Q or broad-center termination theorem, new ordinary Lychrel number, extension to b=3 modulo4, or literature novelty claim is made.',
        ],
        'remaining_questions': [
            'Strengthen the actual base-122 recurrent-region constraints across more coordinates or impose complete finite-center compatibility on the surviving mixed-branch structures.',
            'Develop an analogous finite-center and inverse-depth theory for stationary-positive odd bases b=3 modulo4, retaining the known special behavior in bases51 and767.',
            'Explore constructive correlated center returns in other compatible bases such as26 and the remaining raw-core persistence problem.',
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


