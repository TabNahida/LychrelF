"""Bind padding rank, exact ancestry, finite return edges, and odd pulse obstructions."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path

from audit_ancestry_checkpoint import previous, NEW_ARTIFACTS, PACKAGES

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/twisted_checkpoint_verification.json'
OLD_SHA = '83b132e6af0fcdf259f4bfb4500fb5f7ab0198a1486ae650afd2a4094440fdb3'
AUDIT = 'results/ancestry_repository_audit.json'
TESTS = 'results/ancestry_checkpoint_test_summary.json'
OUTPUT = 'results/ancestry_checkpoint_verification.json'
PROOFS = ('docs/base122-padding-rank.md', 'docs/base122-image-depths.md',
          'docs/base122-image-returns.md', 'docs/odd-pulse-double-preimages.md')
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
    """Match successful reports to current inputs and retain exact claim limits."""
    validations, certificates = {}, {}
    for package in PACKAGES:
        filename = 'results/'+package+'_certificate.json.gz'
        certificate = read(filename)
        validation = read('results/'+package+'_validation.json')
        suffix = '_verified' if package == 'base122_image_returns' else '_independently_verified'
        assert validation['status'] == package+suffix
        assert validation['certificate'] == filename
        assert validation['certificate_sha256'] == digest(filename)
        for data in (certificate, validation):
            assert data['checkpoint'] == OLD and data['checkpoint_sha256'] == OLD_SHA
            assert data['preserved_non_overview_bindings'] == 3214
            for name, expected in data.get('source_hashes', {}).items():
                assert digest(name) == expected, (package, name)
        certificates[package] = certificate
        validations[package] = without_hashes(validation)

    rank = certificates['base122_padding_rank']
    for field in ('L_membership_unchanged_by_positive_padding',
                  'all_actual_broad_outputs_belong_to_L',
                  'backward_padding_rigidity_on_L', 'padding_rank_nonincreasing_on_L',
                  'positive_half_block_edges_decrease_rank_by_block_count',
                  'all_positive_half_block_return_cycles_excluded',
                  'exceptional_modular_block_counts_included'):
        assert rank[field] is True
    for field in ('all_broad_orbits_terminate_asserted',
                  'all_narrow_orbits_terminate_asserted',
                  'all_self_similarity_mechanisms_excluded_asserted',
                  'ordinary_lychrel_existence_asserted'):
        assert rank[field] is False
    checked_rank = validations['base122_padding_rank']
    assert checked_rank['prefix_counts'] == [[4,2,4,2], [8,4,2,1], [16,8,2,1], [32,16,2,1]]
    assert checked_rank['complete_width_seven_preimages'] == 4
    assert checked_rank['membership_checks'] == 120048
    assert checked_rank['defined_map_image_checks'] == 105043
    assert checked_rank['rank_checks'] == 965
    assert checked_rank['new_producer_arithmetic_imported'] is False

    depths = certificates['base122_image_depths']
    assert depths['all_positive_depths_and_half_blocks'] is True
    assert depths['exact_reduced_language'] == 'Image(Fhat^(d-1), L)'
    assert depths['maximum_image_depth_for_width_n'] == 'n+1'
    assert depths['maximum_positive_time_padding_rank_from_width_m'] == 'floor((m+1)/8)'
    assert depths['noncritical_coordinatewise_period_four_limits_excluded'] is True
    for field in ('all_coordinatewise_period_four_limits_excluded',
                  'all_width_termination_asserted', 'ordinary_lychrel_existence_asserted'):
        assert depths[field] is False
    checked_depths = validations['base122_image_depths']
    assert checked_depths['complete_padded_residual_cases'] == 360144
    assert checked_depths['finite_ancestry_witnesses_replayed'] == 364
    assert checked_depths['ordinary_image_targets_checked'] == 356244
    assert checked_depths['new_producer_arithmetic_imported'] is False
    assert checked_depths['all_depth_reduction_uses_certified_backward_law'] is True

    search = certificates['base122_image_returns']
    checked_search = validations['base122_image_returns']
    assert checked_search['queries_bound'] == 41
    assert checked_search['query_status_counts'] == {'sat': 7, 'unsat': 18, 'unknown': 16}
    for data in (search, checked_search):
        for field in ('solver_unsat_used_as_proof', 'positive_cycle_found', 'infinite_seed_found'):
            assert data[field] is False
        assert len(data['finite_witnesses']) == 7
    assert checked_search['independent_whole_integer_replay'] is True
    assert checked_search['all_sat_vertices_have_literal_U_preimages'] is True
    assert checked_search['query_regeneration_shares_producer_encoding'] is True
    assert checked_search['finite_witness_rank_inequalities_checked'] is True
    dependency = search['padding_rank_dependency']
    assert dependency['certificate'] == 'results/base122_padding_rank_certificate.json.gz'
    assert dependency['certificate_sha256'] == digest(dependency['certificate'])
    assert dependency['validation_report'] == 'results/base122_padding_rank_validation.json'
    assert dependency['validation_report_sha256'] == digest(dependency['validation_report'])
    for witness in checked_search['finite_witnesses']:
        assert witness['half_blocks'] == [1] and witness['is_cycle'] is False
        assert witness['vertex_U_padding_depths'] == [1, 0]
        assert witness['edge_rank_inequality_slacks'] == [0]
        assert all(0 <= lifetime < 1000 for lifetime in witness['vertex_successful_lifetimes'])
    queries = read('results/base122_image_returns_solver_queries.json.gz')
    assert isinstance(queries, list) and len(queries) == 41

    odd = certificates['odd_pulse_double_preimages']
    assert odd['schema'] == 'odd-pulse-double-preimages-v1'
    assert odd['uniform_nonstationary_pulse_double_preimage_emptiness'] is True
    assert odd['uniform_third_avoidance_emptiness'] is True
    assert odd['inverse_prefix_languages_stabilize_at_depth'] == 2
    for field in ('ordinary_lychrel_existence_asserted',
                  'all_width_finite_center_termination_asserted',
                  'all_reached_third_prefixes_have_zero_quotient'):
        assert odd[field] is False
    checked_odd = validations['odd_pulse_double_preimages']
    for field, expected in (('control_bases', 390), ('critical_control_bases', 52),
                            ('exact_double_predecessor_graphs', 116), ('affine_cases', 118),
                            ('normal_transition_cases', 96),
                            ('feasible_normal_transition_cases', 30),
                            ('unbounded_infeasible_systems', 86),
                            ('inverse_prefix_languages_stabilize_at_depth', 2)):
        assert checked_odd[field] == expected
    assert checked_odd['uniform_third_avoidance_emptiness_verified'] is True
    assert checked_odd['dead_reached_prefix_counterexample_verified'] is True
    assert checked_odd['finite_center_termination_asserted'] is False
    defect = odd['dead_reached_prefix_witness']
    assert (defect['base'], defect['prefix_length'], defect['reference_r'],
            defect['height'], defect['actual_normalized_carry'],
            defect['naive_exact_normalized_carry'], defect['lift_quotient']) == (
                185, 40, 45, -1, 185, -1, 1)
    assert defect['lower_path_complete_and_avoids_S'] is True
    assert defect['outer_complete_path_asserted'] is False
    assert defect['finite_center_realizability_asserted'] is False
    return validations


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'ancestry_repository_audit_passed'
    assert not audit['errors'] and audit['git_diff_check_passed']
    assert audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_twisted_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 3214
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
        OLD, 'results/twisted_repository_audit.json',
        'results/twisted_checkpoint_tests.log', 'results/twisted_checkpoint_test_summary.json'}
    report = {
        'status': 'ancestry_checkpoint_verified',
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
        'verification_script': 'scripts/audit_ancestry_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_ancestry_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validations,
        'proved_results': [
            'For the base-122 broad map, membership in the exact residual image language L is invariant under twisted padding U, and every actual output lies in L. Exact backward stripping on L makes U-rank nonincreasing.',
            'Every positive mixed half-block return cycle is excluded at every finite center width and every positive block count, including modular exceptions 10 and 110. Each L-source edge consumes at least its block count of existing U-rank.',
            'For all d,k>=1, U^k(C) is an actual d-fold broad-map image exactly when C belongs to Fhat^(d-1)(L). Thus d<=width(C)+1, and any actual orbit from width m has positive-time U-rank at most floor((m+1)/8).',
            'The four noncritical necessary period-four rays cannot be coordinatewise eventual period-four limits of actual finite-seed Q orbits. Such an actual periodic-limit orbit must eventually retain the critical head and reduce to the raw core.',
            'In every stationary-positive odd base b=1 modulo 4 above five, every nonstationary critical-pulse word has an empty double-predecessor language. The necessary prefix languages satisfy Pre^d(S)=Pre^2(S) for all d>=2, with unrestricted final carries.',
        ],
        'finite_evidence': [
            'Independent padding-rank controls check 120048 membership cases, 105043 defined map images, 965 rank cases, all four width-seven boundary preimages, and every local forward path emitting the selected four-pair head.',
            'Independent ancestry controls check 360144 padded residual cases, replay 364 finite ancestry witnesses, and compare 356244 ordinary radial image targets with literal finite images.',
            'Forty-one retained exact SMT queries give 7 SAT, 18 uncertified UNSAT, and 16 UNKNOWN results. All seven open edges have literal image witnesses, consume one existing padding layer, and have terminating endpoints. No solver UNSAT result is a theorem premise.',
            'Odd-pulse controls cover 390 favorable bases through 2001, including 52 critical bases and 116 exact double-predecessor graphs. Independent integer elimination verifies 118 unbounded affine cases; the 96 ordinary cases have 18 normal, 6 dead endpoint, 6 forbidden landmark and 66 infeasible cases.',
        ],
        'failed_routes_and_limits': [
            'The excluded base-122 cycles are one specified padding mechanism. Rank-zero infinite broad trajectories, aperiodic limiting behavior, the critical-head raw core, and other embeddings remain open.',
            'Finite compatible return edges consume initial padding and do not provide recurrent growth. The complete ancestry theorem uses induction from exact backward stripping, not the interrupted two-layer determinization.',
            'Odd language stabilization is restricted to stationary-positive b=1 modulo 4 above five and necessary prefixes. It is not a finite-center closure theorem. The reached-prefix quotient defects remain valid; complete-path elimination retains them until their next edge fails.',
            'No new ordinary Lychrel number, universal Q or center termination theorem, or literature novelty claim is made at this checkpoint.',
        ],
        'remaining_questions': [
            'Study actual base-122 persistence with bounded padding rank, including the critical-head raw core and nonperiodic limits; a positive U-cycle is no longer a viable target.',
            'Transfer uniform odd prefix obstructions to actual finite-center entry bounds with every central boundary checked, then address the distinct b=3 modulo 4 class.',
            'Explore correlated return structures in other compatible bases, especially the broader base-26 center system.',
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


