"""Bind second preimages, sharp delays, image languages, and a critical basin."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path

from audit_recurrence_checkpoint import previous, NEW_ARTIFACTS, PACKAGES

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/structure_checkpoint_verification.json'
OLD_SHA = 'd00bbeb7ad1c6141a5f30bfbfe732e7a8e75446b03598ed45eff84874b951203'
AUDIT = 'results/recurrence_repository_audit.json'
TESTS = 'results/recurrence_checkpoint_test_summary.json'
OUTPUT = 'results/recurrence_checkpoint_verification.json'
PROOFS = ('docs/base767-sharp-delay.md', 'docs/odd-repeated-preimage-strips.md',
          'docs/quaternary-normalized-images.md', 'docs/base122-head-basin.md')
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
        if package == 'odd_repeated_preimage_strips':
            assert validation['passed'] is True
        else:
            assert validation['status'] == package+'_independently_verified'
            assert validation['certificate'] == filename
        assert validation['certificate_sha256'] == digest(filename)
        for data in (certificate, validation):
            assert data['checkpoint'] == OLD and data['checkpoint_sha256'] == OLD_SHA
            assert data['preserved_non_overview_bindings'] == 1315
        validations[package] = without_hashes(validation)
    strips = read('results/odd_repeated_preimage_strips_certificate.json.gz')
    assert strips['schema'] == 'odd-repeated-preimage-strips-v1'
    assert strips['all_positive_odd_bases_theorem']
    assert strips['height_invariant'] == [-1, 0, 1]
    assert strips['fixed_output_carry_state_bound'] == 16
    assert strips['second_predecessor_phase_bound'] == 192
    assert strips['intermediate_avoidance_phase_bound'] == 384
    assert strips['switch_landmarks_per_root_block_bound'] == 12
    assert strips['unbounded_height_escape_systems'] == 64
    assert strips['maximum_control_base'] == 1001
    assert len(strips['bases']) == 322
    assert not strips['all_temporal_ranks_bounded_asserted']
    assert not strips['finite_center_realizability_asserted']
    assert not strips['all_critical_growth_cycles_excluded_asserted']
    assert not strips['ordinary_lychrel_existence_asserted']
    strips_check = validations['odd_repeated_preimage_strips']
    assert strips_check['control_bases'] == 322
    assert strips_check['critical_control_bases'] == 38
    assert strips_check['complete_graphs'] == 644
    assert strips_check['complete_local_state_output_cases'] == 54720
    assert strips_check['unbounded_escape_systems'] == 64
    assert strips_check['maximum_observed_layer_states'] == 68
    assert not strips_check['all_base_conclusion_from_finite_sampling']
    assert not strips_check['finite_center_realizability_asserted']
    sharp = read('results/base767_sharp_delay_certificate.json.gz')
    assert sharp['maximum_entry_delay_three_is_sharp_at_arbitrarily_large_widths']
    assert sharp['minimum_width_realizing_first_S_entry_at_time_three'] == 133
    assert not sharp['infinite_Q_survival_asserted']
    assert not sharp['ordinary_lychrel_existence_asserted']
    images = read('results/quaternary_normalized_images_certificate.json.gz')
    assert images['all_width_exact_normalized_image_language']
    assert images['universal_padding_pairs'] == 3
    assert images['universal_padding_pairs_is_sharp']
    assert images['dfa']['state_count'] == 234
    assert not images['all_normalized_cycles_are_fixed_asserted']
    assert not images['ordinary_lychrel_existence_asserted']
    basin = read('results/base122_head_basin_certificate.json.gz')
    assert basin['head_occurrence_times_form_one_interval']
    assert basin['maximum_entry_delay_at_width_at_least_34'] == 4
    assert basin['proved_minimum_initial_width_for_any_head_occurrence'] == 34
    assert basin['infinitely_many_head_occurrences_reduce_to_raw_core_persistence']
    assert not basin['infinite_finite_Q_seed_asserted']
    assert not basin['ordinary_lychrel_existence_asserted']
    return validations


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'recurrence_repository_audit_passed'
    assert not audit['errors'] and audit['git_diff_check_passed']
    assert audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_structure_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 1315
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
        OLD, 'results/structure_repository_audit.json',
        'results/structure_checkpoint_tests.log', 'results/structure_checkpoint_test_summary.json'}
    report = {
        'status': 'recurrence_checkpoint_verified',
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
        'verification_script': 'scripts/audit_recurrence_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_recurrence_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validations,
        'proved_results': [
            'In every odd base admitting a stationary Q root, exact second stationary-prefix preimages have alternating bit height in {-1,0,1} and a layered NFA with at most 192 states per spatial phase, or 384 when excluding S as the intermediate row. Carry switches lie at at most twelve modular landmarks per root block; no arbitrary temporal-rank theorem is asserted.',
            'In base767 a fixed66-pair exterior with central digit142 repeated m times first reaches S at time3 for every m>=1. Width133 is the smallest possible width for this exact first-entry delay.',
            'The normalized radial Q-image language in base4 has an exact234-state DFA. Every accepted word W is realized with exactly three exterior twos by a source of width width(W)+5, and three is sharp.',
            'Two literal same-width maps on genuine normalized Q-image sources prohibit a strict radius-three prefix-only potential. They are different full centers and do not establish a temporal cycle.',
            'In base122 the selected17-pair critical head occurs in one time interval. Any occurrence requires initial width at least34 and first entry by time4; a literal witness attains4. Infinite recurrence of this head is equivalent to raw-core persistence.',
        ],
        'finite_evidence': [
            'The odd second-preimage checker verifies 64 unbounded affine escape systems and separately controls 322 positive odd bases through 1001, including 38 critical bases, with 644 complete graph-language comparisons and 54720 local state/output cases. The maximum observed phase size is 68. Finite controls are not the all-base proof.',
            'The base767 family has67 complete exterior carry layers and unary subset sizes8,64,64,64,64,64, with exact equality at layers4 and5. Both center parities are checked; a772-node exact language certificate excludes first time3 entry at width132.',
            'The quaternary image checker reconstructs234 states and1638 transitions, saturation after three output twos, both central parities, the empty word, sharpness and all30812 radial descriptions through width10.',
            'The base122 basin has1318912 words represented by159 nodes. All356352 width33 boundary sources map to eleven complete radial words, each leaving the closed basin in at most three further maps without hitting the head.',
        ],
        'failed_routes_and_limits': [
            'Inverse residue constraints alone are insufficient: the base5 output [8] fails the exact lift equation. Accepted first carry switches occur at bases75 and147 despite entry rank2, so their presence alone does not predict a higher temporal rank.',
            'Base767 rank3 is a genuine finite-center delay at arbitrarily large widths, not just an unfinished-prefix artifact. It does not yield an infinite orbit.',
            'Base9 stationary first symbol6 lies on the relaxed cycle6->5->4->2->6, preventing a universal single-symbol strict rank. It is not an actual finite-center cycle.',
            'The exact quaternary image restriction still permits projected transitions141->140 and140->141. A deeper-context or recurrent-state invariant is needed; all-period collapse remains open.',
            'The capped base122 forward graph supplies no nonreturn proof. Complete inverse languages and finite center coverage establish the actual theorem.',
            'No ordinary Lychrel existence or nonexistence theorem, universal auxiliary termination theorem, or novelty claim is made.',
        ],
        'remaining_questions': [
            'Extend the bounded-height second-preimage description to arbitrary repeated inverse depth and use the finite landmark interfaces to control temporal ranks.',
            'Control normalized quaternary cycles with information beyond a radius-three prefix rank, using the exact image DFA.',
            'Construct a nonstationary infinite Q center in a compatible base, either solving raw-core persistence or eventually avoiding the selected critical head.',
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


