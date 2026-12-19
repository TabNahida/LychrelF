"""Bind exact twisted images, finite center bounds, and odd pulse structure."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path

from audit_twisted_checkpoint import previous, NEW_ARTIFACTS, PACKAGES

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/boundary_checkpoint_verification.json'
OLD_SHA = '3015e952fde13693880779869aa6381cdb5f0268879d6986c647f6eff1a4a2bf'
AUDIT = 'results/twisted_repository_audit.json'
TESTS = 'results/twisted_checkpoint_test_summary.json'
OUTPUT = 'results/twisted_checkpoint_verification.json'
PROOFS = ('docs/base122-center-search.md', 'docs/base122-center-images.md',
          'docs/base122-recurrent-centers.md', 'docs/base122-combined-bounds.md',
          'docs/odd-rigid-depth-pulses.md')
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
    """Require the exact successful package reports and their stated scope."""
    validations = {}
    certificates = {}
    for package in PACKAGES:
        filename = 'results/'+package+'_certificate.json.gz'
        certificate = read(filename)
        validation = read('results/'+package+'_validation.json')
        if package == 'odd_rigid_depth_pulses':
            assert validation['passed'] is True
        else:
            status = package+('_verified' if package == 'base122_center_search'
                              else '_independently_verified')
            assert validation['status'] == status
            assert validation['certificate'] == filename
        assert validation['certificate_sha256'] == digest(filename)
        for data in (certificate, validation):
            assert data['checkpoint'] == OLD and data['checkpoint_sha256'] == OLD_SHA
            assert data['preserved_non_overview_bindings'] == 3122
        if package == 'base122_center_search':
            assert certificate['infinite_seed_found'] is False
        else:
            assert certificate['ordinary_lychrel_existence_asserted'] is False
        certificates[package] = certificate
        validations[package] = without_hashes(validation)

    search = certificates['base122_center_search']
    checked_search = validations['base122_center_search']
    for data in (search, checked_search):
        assert data['all_mixed_half_block_cycles_excluded_through_width'] == 7
        assert data['nonmultiple_of_ten_half_block_cycles_excluded_through_width'] == 9
        assert data['solver_unsat_used_as_proof'] is False
        assert data['infinite_seed_found'] is False
    assert checked_search['census_sources'] == 86097312
    assert checked_search['census_rows'] == 10
    assert checked_search['complete_second_column_replay']
    assert checked_search['independent_generating_function_counts']
    assert checked_search['column_schedules_distinct_but_enumeration_shared']
    assert checked_search['maximal_lifetime_witnesses_integer_replayed'] == 10
    assert checked_search['sat_edges_integer_replayed'] == 1
    assert len(search['census']) == 10
    assert all(row['survivors'] == 0 for row in search['census'])
    assert sum(row['sources'] for row in search['census']) == 86097312
    probe = read('results/base122_center_search_solver_probe.json')
    assert not probe['solver_unsat_used_as_proof']
    assert not probe['unsat_independently_certified']
    assert isinstance(read('results/base122_center_search_solver_queries.json.gz'), list)
    witness = read('results/base122_center_search_witness.json')
    assert witness['status'] == 'sat' and witness['sat_model_replayed']
    assert witness['width'] == 12 and witness['half_blocks'] and witness['blocks'] == 1
    assert not witness['fixed_center']
    assert len(witness['literal_eight_map_trace']) == 8
    assert witness['source_successful_lifetime'] == 98
    assert witness['target_successful_lifetime'] == 30

    images = certificates['base122_center_images']
    assert images['all_positive_half_blocks_have_same_exact_residual_image_language']
    assert images['every_accepted_center_has_preimage_for_one_half_block']
    assert images['one_half_block_source_width_overhead'] == 7
    assert images['cycle_vertices_must_belong_to_residual_language']
    assert images['every_accepted_center_persists_asserted'] is False
    assert images['twisted_return_multiplier_mod121'] == 46
    assert images['twisted_return_multiplier_order_mod121'] == 110
    assert images['odd_width_return_target_mod123'] == 112
    assert images['dfa']['complete']
    assert validations['base122_center_images']['complete_dfa_reconstructed']
    assert validations['base122_center_images']['finite_center_witnesses_replayed'] == 246
    assert validations['base122_center_images']['complete_residual_controls'] == 30012
    assert validations['base122_center_images']['complete_literal_image_targets'] == 89061
    assert validations['base122_center_images']['twisted_modular_control_cases'] == 26620

    recurrent = certificates['base122_recurrent_centers']
    assert recurrent['infinite_narrow_one_step_padding_necessity']
    assert recurrent['same_padded_seed_infinite_survival_equivalence']
    assert recurrent['positive_mixed_half_block_cycles_suffice']
    assert recurrent['all_narrow_widths_through_nine_terminate']
    assert recurrent['all_width_termination_asserted'] is False
    assert recurrent['finite_center_infinite_orbit_asserted'] is False
    assert recurrent['unclosed_graph_paths_asserted_realizable'] is False
    assert recurrent['finite_forcing_successful_maps'] == 29
    assert recurrent['maximum_dead_prefix_rank'] == 27
    assert recurrent['departure_rank'] == 26
    assert validations['base122_recurrent_centers']['literal_padding_controls'] == 30014
    assert validations['base122_recurrent_centers']['broad_boundary_sources'] == 366
    assert validations['base122_recurrent_centers']['imports_producer_arithmetic'] is False

    odd = certificates['odd_rigid_depth_pulses']
    assert odd['exact_intermediate_word_count_theorem'] == (
        '2^q, q<=2; all stationary-positive b=1 mod4 above5')
    assert odd['nonstationary_pulses_have_no_S_predecessor']
    assert odd['uniform_third_avoidance_emptiness_asserted'] is False
    assert odd['finite_center_realizability_asserted'] is False
    checked_odd = validations['odd_rigid_depth_pulses']
    assert checked_odd['control_bases'] == 190
    assert checked_odd['mode_cases'] == 28
    assert checked_odd['constructive_cases'] == 12
    assert checked_odd['excluded_unbounded_systems'] == 126
    assert checked_odd['forbidden_critical_triples'] == 4
    assert checked_odd['exact_intermediate_projection_theorem_verified']
    assert checked_odd['third_avoidance_reduction_is_exact']
    assert checked_odd['third_prefix_exact_lift_counterexample_verified']
    assert checked_odd['uniform_temporal_depth_bound_asserted'] is False
    defect = odd['quotient_defect_witness']
    assert (defect['base'], defect['prefix_length'], defect['reference_r'],
            defect['height'], defect['actual_normalized_carry'],
            defect['naive_exact_normalized_carry'], defect['lift_quotient']) == (
                1205, 602, 300, -1, 1205, -1, 1)
    assert defect['lower_path_complete_and_avoids_S']
    assert defect['outer_complete_path_asserted'] is False
    assert defect['finite_center_realizability_asserted'] is False
    assert defect['complete_third_avoiding_accepting_states'] == 0

    combined = read('results/base122_combined_bounds_validation.json')
    assert combined['status'] == 'base122_combined_bounds_verified'
    assert combined['checkpoint'] == OLD and combined['checkpoint_sha256'] == OLD_SHA
    for name, expected in combined['source_hashes'].items():
        assert digest(name) == expected, ('combined-bound input', name)
    assert combined['all_narrow_widths_through_fourteen_terminate']
    assert combined['narrow_width_lifetime_bounds'] == [
        39, 38, 37, 36, 35, 34, 33, 32, 31, 158, 157, 194, 193, 290, 314]
    assert combined['maximum_bound'] == 314
    assert combined['whole_census_reconstructed_by_this_script'] is False
    assert combined['unfiltered_odd_broad_termination_asserted'] is False
    assert combined['all_width_termination_asserted'] is False
    assert combined['ordinary_lychrel_existence_asserted'] is False
    validations['base122_combined_bounds'] = without_hashes(combined)
    return validations


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'twisted_repository_audit_passed'
    assert not audit['errors'] and audit['git_diff_check_passed']
    assert audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_boundary_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 3122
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
        OLD, 'results/boundary_repository_audit.json',
        'results/boundary_checkpoint_tests.log', 'results/boundary_checkpoint_test_summary.json'}
    report = {
        'status': 'twisted_checkpoint_verified',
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
        'verification_script': 'scripts/audit_twisted_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_twisted_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validations,
        'proved_results': [
            'Every positive base-122 half-block has the same exact residual finite-image language. Its complete finite-center recognizer has a constructive preimage converse with width overhead seven; every growth-return cycle vertex must belong to that language.',
            'Base122 half-block return edges satisfy d-95=46^k(c-95) modulo 121, with multiplier order 110. Odd-width return targets are 112 modulo 123. These restrictions retain mixed edge lengths and distinguish exceptional total block counts.',
            'Every infinite narrow base-122 center has a one-step four-pair complemented prefix. Exact padding transports the broad inner orbit; a complete acyclic quotient gives forcing after 29 successes and bounds finite escape.',
            'Combining the complete filtered census with exterior forcing proves termination of every narrow base-122 center through retained width 14. The width-specific upper bounds are 39,38,37,36,35,34,33,32,31,158,157,194,193,290,314.',
            'For every stationary-positive odd base b=1 mod 4 above 5, the intermediate W1 words in complete necessary chains W2->W1->S are exactly the 2^q subsets of isolated critical pulses, q<=2. No nonstationary pulse has S as a predecessor.',
            'The third avoiding necessary-prefix language is exactly the union of double-predecessor languages of the at most three nonstationary pulse words. Uniform emptiness of that union is not asserted.',
        ],
        'finite_evidence': [
            'A complete census covers 86,097,312 radial sources in ten explicitly filtered width classes. It excludes every selected mixed half-block cycle through center width 7, and total-half-block-count-not-divisible-by-ten cycles at widths 8 and 9. The second-column replay has a distinct arithmetic schedule but shares the enumeration; independent generating-function counts check each class size.',
            'One literal width 12 source has an eight-map twisted edge to a different center. Its source and target terminate after 98 and 30 successful maps. The source is outside the exact residual image language, so this edge cannot lie on any positive-half-block return cycle.',
            'The complete image DFA is independently reconstructed; controls include 246 constructed finite preimages, 30,012 residual centers, 89,061 literal image targets and 26,620 modular cases.',
            'Recurrent-center checks include 30,014 literal padding controls and 366 small broad boundary sources. The combined-bound report checks the exact census rows and the modulo 123 residual condition; it relies on the separately bound full census replay.',
            'The odd pulse validator checks 190 stationary-positive control bases, 28 affine mode cases, 12 affine construction cases, 126 excluded unbounded systems and four critical triple exclusions.',
            'A reached third prefix in base 1205 has phase 602, reference r=300, H=-1 and normalized carry 1205, rather than the proposed exact value -1. Its lower second path is complete, but the outer prefix is not claimed extendable; complete third avoidance is empty in this control base.',
        ],
        'failed_routes_and_limits': [
            'An actual finite return edge is insufficient for a cycle or infinite persistence. Membership in the exact residual image language is also insufficient for persistence.',
            'At broad center widths 8 and 9, cycles with total half-block count divisible by ten remain outside the census exclusion. The narrow termination theorem through width 14 does not settle these exceptional broad cycle classes.',
            'The width 14 narrow termination proof cannot be extrapolated: the next residual census has a modulo 121 condition not implied by an arbitrary actual image.',
            'The odd 2^q bound counts intermediate W1 words, not W2 inputs or temporal inverse depth. The base 1205 reached-prefix defect refutes exact zero-quotient lifting for all reached third prefixes, not necessarily for complete third paths.',
            'Solver UNSAT responses are not used as proofs. No ordinary Lychrel existence or nonexistence theorem, all-width auxiliary termination theorem, finite realization of the odd necessary paths, or novelty claim is made.',
        ],
        'remaining_questions': [
            'Combine the exact residual image language with mixed-half-block return dynamics in the remaining exceptional residue classes.',
            'Strengthen the base-122 finite escape argument to control residual centers beyond the fully justified census classes.',
            'Determine whether every nonstationary odd pulse has an empty double-predecessor language in the favorable base class, while retaining quotient defects on reached prefixes.',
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


