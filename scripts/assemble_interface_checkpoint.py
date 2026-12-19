"""Bind exact strips, deeper transfer, period collapse, and compatible heads."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path

from audit_interface_checkpoint import previous, NEW_ARTIFACTS, SCOUT_ARTIFACTS, PACKAGES

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/recurrence_checkpoint_verification.json'
OLD_SHA = '03a54a053f2753ef27956b10c388971f9250686c4578aab99c2a013be6db6c36'
AUDIT = 'results/interface_repository_audit.json'
TESTS = 'results/interface_checkpoint_test_summary.json'
OUTPUT = 'results/interface_checkpoint_verification.json'
PROOFS = ('docs/odd-live-preimage-strips.md', 'docs/odd-deeper-preimage-transfer.md',
          'docs/quaternary-period-collapse.md', 'docs/compatible-temporal-heads.md')
ARTIFACTS = tuple('results/'+name for name in NEW_ARTIFACTS+SCOUT_ARTIFACTS)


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
        if package == 'odd_deeper_preimage_transfer':
            assert validation['passed'] is True
        else:
            assert validation['status'] == package+'_independently_verified'
            assert validation['certificate'] == filename
        assert validation['certificate_sha256'] == digest(filename)
        for data in (certificate, validation):
            assert data['checkpoint'] == OLD and data['checkpoint_sha256'] == OLD_SHA
            assert data['preserved_non_overview_bindings'] == 1351
        assert certificate['ordinary_lychrel_existence_asserted'] is False
        validations[package] = without_hashes(validation)
    strips = read('results/odd_live_preimage_strips_certificate.json.gz')
    assert strips['second_switch_has_no_successor_all_qualifying_bases']
    assert strips['complete_second_switch_exception_base'] == 5
    assert strips['exact_integer_strip_for_all_qualifying_bases_above_five']
    assert strips['first_switch_landmark_bound_above_five'] == 4
    assert strips['phase_state_bound_above_five'] == 160
    assert strips['avoidance_phase_state_bound_above_five'] == 320
    assert strips['candidate_carry_height_bound'] == 40
    assert not strips['arbitrary_inverse_depth_asserted']
    assert not strips['finite_center_realizability_asserted']
    assert not strips['all_base_conclusion_from_finite_sampling']
    strips_check = validations['odd_live_preimage_strips']
    assert strips_check['control_bases'] == 322 and strips_check['complete_graphs'] == 644
    assert strips_check['unbounded_dead_endpoint_inequalities'] == 16
    transfer = read('results/odd_deeper_preimage_transfer_certificate.json.gz')
    assert transfer['maximum_critical_control_base'] == 1001
    assert transfer['third_layer_nonempty_bases'] == [5, 51, 767]
    assert not transfer['all_base_rank_bound_asserted']
    assert not transfer['prefix_landmark_witness_finite_center_asserted']
    transfer_check = validations['odd_deeper_preimage_transfer']
    assert transfer_check['critical_control_bases'] == 38
    assert transfer_check['complete_deeper_graphs'] == 44
    assert transfer_check['literal_three_map_witness_verified']
    assert transfer_check['fourth_depth_landmark_witness_is_prefix_only']
    collapse = read('results/quaternary_period_collapse_certificate.json.gz')
    for name in ('all_finite_normalized_Q_squared_cycles_are_fixed',
                 'all_positive_period_growth_languages_equal_L1',
                 'every_infinite_finite_seed_Q_orbit_eventually_enters_L1'):
        assert collapse[name]
    assert not collapse['uniform_source_width_or_period_cutoff_used']
    assert collapse['interfaces']['profile_count'] == 26
    assert collapse['interfaces']['total_saved_arcs'] == 2070
    assert collapse['interfaces']['every_terminal_nonself_relation_is_acyclic']
    collapse_check = validations['quaternary_period_collapse']
    assert collapse_check['interfaces']['terminal_graphs_checked'] == 52
    assert collapse_check['interfaces']['exact_terminal_edges'] == 643
    assert collapse_check['small_boundary']['normalized_radial_sources'] == 35
    assert collapse_check['bounded_normalized_states_checked'] == 26411
    heads = read('results/compatible_temporal_heads_certificate.json.gz')
    assert heads['base122_endpoint_prefix_return_forcing'] == {'2': 50, '3': 36}
    assert heads['base122_coordinatewise_period_two_or_three_limit_is_stationary']
    assert heads['base122_such_limits_reduce_to_raw_core_persistence']
    assert heads['base26_nonstationary_period_two_necessary_ray_exists']
    for name in ('all_temporal_periods_classified', 'base122_eventual_head_avoidance_excluded',
                 'finite_center_realization_of_necessary_rays_asserted', 'infinite_finite_Q_seed_asserted'):
        assert not heads[name]
    return validations


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'interface_repository_audit_passed'
    assert not audit['errors'] and audit['git_diff_check_passed']
    assert audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_recurrence_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 1351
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
        OLD, 'results/recurrence_repository_audit.json',
        'results/recurrence_checkpoint_tests.log', 'results/recurrence_checkpoint_test_summary.json'}
    report = {
        'status': 'interface_checkpoint_verified',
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
        'proof_documents_sha256': {name: digest(name) for name in sorted(proofs)},
        'overview_documents_sha256': {name: digest(name) for name in ('README.md', 'docs/experiments.md')},
        'artifacts_sha256': {name: digest(name) for name in sorted(artifacts)},
        'repository_audit': AUDIT, 'repository_audit_sha256': digest(AUDIT),
        'verification_script': 'scripts/audit_interface_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_interface_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validations,
        'proved_results': [
            'In every qualifying odd base above five, complete second-preimage paths have no second-addition carry switch and obey the exact integer strip rho=r+m*h. First carry switches are confined to the critical reference phases and their successors, at most four sites. Exact NFA bounds are 160 or 320 states per spatial phase.',
            'Every second carry switch in these second-preimage graphs has no successor. Base five is the unique possible complete-word exception, at the final edge; exact words witness that exception.',
            'A literal base51 finite three-map orbit violates the old three-height representation at inverse depth three. A separate complete necessary fourth-preimage path violates the twelve-landmark filter, without an asserted finite center.',
            'Every finite normalized quaternary Q-squared cycle is fixed. Every infinite finite-seed Q orbit eventually has exact two-map growth, and L_p=L_1 for every positive integer p.',
            'In base122, successful endpoint returns of the first 50 pairs after two maps, or the first 36 after three maps, force the selected critical head at every phase. Coordinatewise eventual period two or three therefore forces stationary limits and raw-core persistence.',
            'Base26 has nonstationary temporal-period-two necessary rays; no compatible finite center is established.',
        ],
        'finite_evidence': [
            'The exact-strip checker verifies 16 unbounded affine endpoint inequalities and separately compares 644 complete graphs across 322 qualifying odd bases through 1001. The base-five unrestricted and aligned languages have 368 and 240 words, or 268 and 140 with intermediate avoidance.',
            'All 38 critical positive odd bases through 1001 have complete third-product controls. Only bases5,51,767 have nonempty third avoidance layers within that range; 44 deeper graphs are checked in total.',
            'The quaternary proof reconstructs a closed system of 26 profiles with 2070 carry arcs and 52 exact terminal graphs. Their 643 terminal edges have no nontrivial cycle. It separately checks 35 small boundary states and 26411 bounded normalized states.',
            'The compatible-base checker reconstructs complete base122 period-two and period-three graphs with 6139 and 7639 vertices, and a base26 period-two graph with 516 vertices.',
            'The saved base26 C++ scout examines 10418409 radial sources through width8 for one prescribed 22-map center return and finds none. This is producer-only bounded evidence, not a premise of any all-width theorem.',
        ],
        'failed_routes_and_limits': [
            'The stronger odd strip is an integer equality; retaining modular-wrap sites m-2 and m+2 only gives a weaker eight-site filter. Exact arithmetic reduces it to four.',
            'The three-height strip and original twelve landmarks do not persist unchanged at arbitrary inverse depth; explicit third- and fourth-depth witnesses prohibit that extrapolation.',
            'The quaternary proof retains a source lookahead symbol, two carry rows, recurrent prefix components and injective exact terminal encodings. Short-prefix and additive-weight scouts alone did not prove period collapse.',
            'A capped base122 period-four graph is incomplete, and the base26 necessary-ray center search is bounded. No all-period compatible-base classification follows.',
            'No ordinary Lychrel existence or nonexistence theorem, universal auxiliary termination theorem, or novelty claim is made.',
        ],
        'remaining_questions': [
            'Find a replacement invariant for arbitrary odd inverse depth, using the exact second-layer critical interfaces without assuming the old three heights or landmarks survive.',
            'Transfer the quaternary recurrent-interface method to bases with an ordinary reverse-and-add embedding, and seek actual finite centers for nonstationary compatible rays.',
            'Classify higher temporal periods in compatible bases and distinguish necessary infinite rays from finite seeds that persist indefinitely.',
        ],
        'git_diff_check_passed': audit['git_diff_check_passed'], 'errors': audit['errors'],
        'count_scope': 'Assembly rejects stale bytes or inventories; the independent final verifier rehashes every manifest binding.',
    }
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'manifest': OUTPUT, 'tests': tests['tests_passed'],
                      'python_sources': len(audit['current_implementation_sha256']),
                      'proof_documents': len(proofs), 'artifacts': len(artifacts)}))


if __name__ == '__main__':
    main()


