"""Bind rigidity and growth proofs after regression and a fresh byte audit."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path

from audit_rigidity_checkpoint import previous, NEW_ARTIFACTS, PACKAGES

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/transport_checkpoint_verification.json'
OLD_SHA = '26e9af7d4f08a2276aa75f7a023d6abef7d872e0b1493084646c12920d7d12d6'
AUDIT = 'results/rigidity_repository_audit.json'
TESTS = 'results/rigidity_checkpoint_test_summary.json'
OUTPUT = 'results/rigidity_checkpoint_verification.json'
PROOFS = ('docs/odd-noncritical-growth.md', 'docs/five-critical-growth.md',
          'docs/critical-head-defects.md', 'docs/quaternary-auxiliary-normalization.md')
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
        expected_status = ('validated' if package == 'critical_head_defects'
                           else package+'_independently_verified')
        assert validation['status'] == expected_status
        assert validation['certificate'] == filename
        assert validation['certificate_sha256'] == digest(filename)
        for data in (certificate, validation):
            assert data['checkpoint'] == OLD and data['checkpoint_sha256'] == OLD_SHA
            assert data['preserved_non_overview_bindings'] == 1212
        assert not certificate['ordinary_lychrel_existence_asserted']
        if package == 'critical_head_defects':
            assert not validation['finite_census_used_as_infinite_orbit_proof']
            assert not validation['producer_arithmetic_or_transducer_imported']
            assert validation['all_width_block_proof_remains_written_obligation']
        else:
            assert not validation['ordinary_lychrel_existence_asserted']
        validations[package] = without_hashes(validation)
    odd = read('results/odd_noncritical_growth_certificate.json.gz')
    assert odd['all_noncritical_positive_odd_bases_growth_obstruction_proved']
    assert odd['all_bases_nine_modulo_ten_growth_obstruction_proved']
    assert odd['all_finite_widths_and_times_and_return_lengths']
    assert not odd['critical_bases_classified_by_this_growth_theorem']
    assert not odd['all_Q_orbits_terminate_asserted'] and not odd['finite_base_sampling_used_as_proof']
    assert odd['symbolic_carry_invariant']['counts'] == {
        'local_cases': 5120, 'feasible_local_cases': 338, 'invariant_violations_checked': 15232,
        'preimage_symbol_violations_checked': 2048, 'central_closure_cases': 80}
    five = read('results/five_critical_growth_certificate.json.gz')
    assert five['all_finite_seed_S_growth_cycles_excluded'] and five['mixed_block_count_growth_cycles_excluded']
    assert not five['arbitrary_Q_orbit_termination_asserted']
    assert not five['one_fixed_finite_seed_infinite_survival_asserted']
    assert not five['finite_boundary_checks_used_as_unbounded_proof_without_rank_and_induction']
    critical = read('results/critical_head_defects_certificate.json.gz')
    assert critical['all_width_three_branch_identity'] and critical['unchanged_output_head_iff_critical_domain']
    assert not critical['outer_source_domain_equivalence'] and not critical['base122_backward_persistence']
    assert not critical['infinite_finite_Q_seed_asserted']
    for quaternary in (read('results/quaternary_auxiliary_normalization_certificate.json.gz'),
                       read('results/quaternary_auxiliary_normalization_validation.json')):
        assert quaternary['all_finite_seed_survival_decidable']
        assert quaternary['every_infinite_orbit_eventually_periodic_radial_growth']
        assert not quaternary['every_infinite_orbit_enters_two_map_growth_language_asserted']
    return validations


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'rigidity_repository_audit_passed'
    assert not audit['errors'] and audit['git_diff_check_passed']
    assert audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_transport_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 1212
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
        OLD, 'results/transport_repository_audit.json',
        'results/transport_checkpoint_tests.log',
        'results/transport_checkpoint_test_summary.json'}
    report = {
        'status': 'rigidity_checkpoint_verified',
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
        'verification_script': 'scripts/audit_rigidity_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_rigidity_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validations,
        'proved_results': [
            'For every finite retained-width source in base four, infinite Q survival is decidable by a finite normalized-state algorithm. Every infinite orbit eventually satisfies radial(Q^(2p)(C))=(2)^p radial(C) for some p>=1, and after one more Q map this becomes exact literal padding by p exterior ones.',
            'In every positive noncritical odd base, stationary S depth at time t>=2 requires initial width at least 2*len(S) times that depth. All finite-width S growth cycles, including mixed return lengths, are excluded. This includes every base nine modulo ten.',
            'A normalized pending quantity rho=k+e-f and two invariant modes give a uniform parameter proof of all four stripping premises; the base, period, width, and time are unbounded.',
            'In base five, a complete prefix basin with maximum rank 14 and exact short-width closure proves S-depth(Q^t(C))<=1+max(0,floor((initial_width-14)/2)). All finite-width stationary S growth cycles are excluded even though immediate backward persistence fails.',
            'Critical Q heads have an exact three-branch center law. The original output head survives exactly on the critical-map domain, while the outer Q map always exists.',
            'In bases six and 140, an actual Q image whose successor begins the selected critical head must already begin with that head. Departure cannot be followed by recovery. An actual base-122 counterexample disproves the corresponding backward-persistence extension.',
            'The exact image language following the critical head and any number of tail pairs stabilizes immediately in bases 122 and 140, and after four tail pairs in base six. The literal tail digits and minimal residual-center width are forced.',
        ],
        'finite_evidence': [
            'The quaternary proof uses a complete 416-edge three-pair graph with 27 live prefixes, a stable 16-state image restriction, and all 240 short normalized centers. A separate complete census of 215689 radial inputs through width 12 agrees with direct literal failure or certified two-map growth entry; all observed normalized cycles have period one.',
            'Opposite-order integer elimination independently reconstructs 5120 local parameter cases, 338 feasible cases, 15232 invariant exclusions, 2048 input-symbol exclusions, and 80 empty central closures. Concrete controls rebuild 211885 layer states and 463367 edges in 284 bases through 1001.',
            'The complete base-five predecessor basin contains 9565 prefixes and 12922 edges, with only the S self-loop cyclic. All 3129 exact width-15 boundary sources terminate, with at most 23 successful maps and S depth at most one.',
            'Critical-head validation rebuilds 3507 product-layer states and three tail-image languages, checks 1752 literal branch controls, and replays both maps of the base-122 counterexample.',
        ],
        'failed_routes_and_limits': [
            'The quaternary theorem allows finite periods p>1; period one and universal entry into the earlier 41-state two-map language remain unproved. A width-17 witness first enters that language after ten maps, refuting an apparent five-map transient bound from a smaller census.',
            'Offset values alone do not close the odd-base invariant: the changed A and D modes need endpoint restrictions. Restricting first carries merely to a sampled set is also insufficient; the proof permits all carry pairs in the changed mode.',
            'A literal width-15 base-five source reaches S after three maps, refuting the old 16 digits per block bound. The replacement bound uses delayed entry and a strict width descent.',
            'The base-122 exception proves late entry into the critical head, not a departure-and-reentry cycle or infinite persistence. A trajectory that keeps that head still follows a map equivalent to the raw core.',
            'No universal Q termination theorem, classification of every growth mechanism, new ordinary Lychrel number, or novelty claim is made.',
        ],
        'remaining_questions': [
            'Extend delayed stripping to the other eight previously unresolved critical odd bases, or identify a genuinely repeatable finite-center structure there.',
            'Determine which nonstationary critical-head phases can recur in base 122 while all map domains remain valid.',
            'Determine whether the normalized base-four map admits any cycle of period p>1, or prove every infinite Q orbit eventually enters the earlier two-map growth language.',
            'Keep one fixed finite seed, exact source domains, and ordinary palindrome avoidance explicit in any eventual Lychrel construction.',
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
