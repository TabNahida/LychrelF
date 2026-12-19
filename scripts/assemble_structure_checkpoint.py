"""Bind uniform preimages, exact periods, and quantitative proofs after regression and a fresh byte audit."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path

from audit_structure_checkpoint import previous, NEW_ARTIFACTS, PACKAGES

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/closure_checkpoint_verification.json'
OLD_SHA = '8df73a60e3c6976c4323b7decfb5fc1d8bd2edd2b246530556757fe3c26c1980'
AUDIT = 'results/structure_repository_audit.json'
TESTS = 'results/structure_checkpoint_test_summary.json'
OUTPUT = 'results/structure_checkpoint_verification.json'
PROOFS = ('docs/base767-growth.md', 'docs/odd-stationary-preimages.md',
          'docs/quaternary-period-four.md', 'docs/quaternary-temporal-potential.md',
          'docs/quaternary-period-five-scout.md')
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
        for data in (certificate, validation):
            assert data['checkpoint'] == OLD and data['checkpoint_sha256'] == OLD_SHA
            assert data['preserved_non_overview_bindings'] == 1277
        validations[package] = without_hashes(validation)
    uniform = read('results/odd_stationary_preimages_certificate.json.gz')
    assert uniform['one_step_language_theorem_all_positive_odd_bases']
    assert uniform['all_base_center_transport_two_branches']
    assert not uniform['all_critical_temporal_entry_delays_bounded_asserted']
    assert not uniform['all_critical_growth_cycles_excluded_asserted']
    assert not uniform['all_Q_orbits_terminate_asserted']
    assert not uniform['ordinary_lychrel_existence_asserted']
    odd = read('results/base767_growth_certificate.json.gz')
    assert odd['base_result']['pair_count'] == 66
    assert odd['base_result']['maximum_entry_delay'] == 3
    assert odd['proved_minimum_initial_width'] == 132
    assert [row['maps'] for row in odd['entry_exclusions']] == [1, 2, 3, 4]
    assert all(row['roots'][-1] == 0 for row in odd['entry_exclusions'])
    assert odd['mixed_block_count_growth_cycles_excluded']
    assert not odd['arbitrary_Q_orbit_termination_asserted']
    assert not odd['ordinary_lychrel_existence_asserted']
    period = read('results/quaternary_period_four_certificate.json.gz')
    graph = period['graph']
    assert (graph['state_count'], graph['transition_count'], graph['accepting_center_labels']) == (1094574, 1271500, 78)
    assert graph['complement_accepting_center_labels'] == 0
    assert period['all_width_period_four_exclusion_proved']
    assert not period['all_temporal_periods_excluded']
    assert not period['ordinary_lychrel_existence_asserted']
    potential = read('results/quaternary_temporal_potential_certificate.json.gz')
    assert potential['all_radius_strict_prefix_potential']
    assert potential['quantitative_moving_head_observation_bound']
    assert potential['observation_bound']['terminal_state_additional_allowance'] == 1
    assert not potential['uniform_stabilization_time_asserted']
    assert not potential['all_unbounded_head_embeddings_excluded']
    assert not potential['ordinary_lychrel_existence_or_nonexistence_asserted']
    return validations


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'structure_repository_audit_passed'
    assert not audit['errors'] and audit['git_diff_check_passed']
    assert audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_closure_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 1277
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
        OLD, 'results/closure_repository_audit.json',
        'results/closure_checkpoint_tests.log', 'results/closure_checkpoint_test_summary.json'}
    report = {
        'status': 'structure_checkpoint_verified',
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
        'verification_script': 'scripts/audit_structure_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_structure_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validations,
        'proved_results': [
            'In base767, S-depth k>=1 at any defined time from initial width n requires n>=132+129*(k-1). All finite-center stationary growth cycles are excluded. Four exact finite-entry languages improve the necessary-prefix boundary threshold.',
            'For every odd base with a stationary Q root word, the complete one-step predecessor language has an exact local binary description; the separate proof states all endpoint and critical-triple conditions. This is not a temporal basin extinction theorem.',
            'For every finite retained-width base-four Q source, L4=L1. Together with the frozen predecessor this excludes normalized least periods2,3,4; periods at least5 remain open.',
            'Every radius-r base-four P prefix has a nonnegative integer potential at most A_r, strictly decreasing on every prefix change. A_1=3,A_2=7,A_3=9 and A_r=A_(r-1)+A_(r-3)+2 for r>=4.',
            'Selected successful P sources containing 44 after heads of length at most L number at most A_(L+2)+max(0,2L+4-m0). This forces logarithmic growth of maximal moving heads, with no elapsed-time or all-head exclusion claim.',
        ],
        'finite_evidence': [
            'Base767 backward basin and boundaries use483 saved nodes; four finite entry exclusions use753 more. A separate forward-column checker reconstructs all languages and the stationary word.',
            'The period4 product has1094574 reachable states,1271500 edges,78 accepting center labels, and no accepted center outside L1. Every transition and exact center is independently reconstructed.',
            'Temporal potential local identities and symbolic path envelopes support an all-radius induction; finite prefix relations through radius5,65 rank-table rows and eight literal delayed-change traces provide controls.',
            'An explicitly uncertified period5 scout exhausted21453810 states with no reported acceptance outside L1. The executed source, scope and commands are retained, but no independent period5 graph certificate or theorem is claimed.',
        ],
        'failed_routes_and_limits': [
            'A nonempty width131 necessary basin boundary in base767 does not realize eventual S entry. Exact finite preimages at all possible entry horizons1..4 are empty.',
            'The frozen period4 state cutoff has been superseded by exhaustive computation; no period-independent conclusion follows from periods through4.',
            'The new odd-base one-step structure does not yet control iterated preimages, critical delays, arbitrary Q survival, or all-base growth-cycle exclusion.',
            'The P potential bounds change counts, not waiting times. The largest head among N observations is constrained; an individual nonmonotone head need not satisfy the same lower bound.',
            'No ordinary Lychrel existence or nonexistence theorem or novelty claim is made.',
        ],
        'remaining_questions': [
            'Use the exact odd-base binary preimage language to control repeated critical preimages without a base bound.',
            'Find a period-independent invariant for normalized quaternary Q cycles or a genuine cycle with least period at least5.',
            'Study moving heads that satisfy the potential bound, other encodings, and nonstationary Q centers in bases compatible with an ordinary transport construction.',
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


