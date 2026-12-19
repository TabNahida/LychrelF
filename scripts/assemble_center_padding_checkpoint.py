"""Freeze exact center padding only after regression and a fresh byte audit."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path

from audit_center_padding_checkpoint import previous

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/center_checkpoint_verification.json'
OLD_SHA = 'f9fca08a7ad85deaef5ebccddf9ba48a8c53464d8379bb8c533a7c70a23cee57'
AUDIT = 'results/center_padding_repository_audit.json'
TESTS = 'results/center_padding_checkpoint_test_summary.json'
OUTPUT = 'results/center_padding_checkpoint_verification.json'
PROOF = 'docs/nineteen-center-padding.md'
CERTIFICATE = 'results/nineteen_center_padding_certificate.json.gz'
VALIDATION = 'results/nineteen_center_padding_validation.json'
DIAGNOSTICS = 'results/center_growth_constraints_diagnostics.json'
ARTIFACTS = (CERTIFICATE, VALIDATION, DIAGNOSTICS)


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
    certificate, validation, diagnostic = map(read, ARTIFACTS)
    assert certificate['schema'] == 'nineteen-center-padding-v1'
    assert validation['status'] == 'nineteen_center_padding_independently_verified'
    assert validation['certificate'] == CERTIFICATE
    assert validation['certificate_sha256'] == digest(CERTIFICATE)
    for data in (certificate, validation):
        assert data['checkpoint'] == OLD and data['checkpoint_sha256'] == OLD_SHA
        assert data['preserved_non_overview_bindings'] == 1105
        assert not data['ordinary_lychrel_existence_asserted']
        assert not data['one_fixed_finite_seed_infinite_survival_asserted']
    assert certificate['all_tail_counts_proved']
    assert certificate['arbitrary_finite_centers_and_digit_splits']
    assert not certificate['growth_cycle_found']
    growth = validation['growth_search']
    assert growth['all_declared_inputs_replayed']
    assert growth['declared_inputs'] == 2915361
    assert growth['all_declared_edges_replayed'] == 196
    assert growth['graphs_acyclic'] and growth['maximum_edge_chain'] == 1
    assert not growth['eighteen_map_returns_excluded']
    assert growth['complete_input_replay']['every_input_replayed_by_both_programs']
    assert growth['complete_input_replay']['uint64_safety_checked']
    assert validation['recorded_padding_controls']['exhaustive_controls'] == 17032
    assert validation['eight_growth_edges']['edges_replayed'] == 8
    assert diagnostic['schema'] == 'center-growth-constraints-diagnostics-v1'
    assert not diagnostic['solver_unsat_used_as_mathematical_proof']
    assert not diagnostic['unknown_used_as_exclusion']
    assert len(diagnostic['queries']) == 21
    for row in diagnostic['queries']:
        assert not row['unsat_independently_certified']
        assert row['status'] in ('unsat', 'unknown')
        assert not row['sat_model_replayed']
    return without_hashes(validation)


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'center_padding_repository_audit_passed'
    assert not audit['errors'] and audit['git_diff_check_passed']
    assert audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_center_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 1105
    assert set(audit['new_artifacts_checked']) == {Path(name).name for name in ARTIFACTS}
    assert tests['status'] == 'full_suite_passed'
    assert tests['source_files_unchanged_during_test_run']
    assert tests['tested_implementation_sha256'] == audit['current_implementation_sha256']
    assert tests['auxiliary_sources_sha256'] == audit['auxiliary_sources_sha256']
    assert digest(tests['log']) == tests['log_sha256']

    snapshot = audit['audited_files_sha256']
    required = ARTIFACTS+(PROOF, OLD, TESTS, tests['log'], 'README.md', 'docs/experiments.md')
    assert set(required) <= set(snapshot)
    inventory = {str(path.relative_to(ROOT)) for path in previous.repository_files()
                 if str(path.relative_to(ROOT)) not in (AUDIT, OUTPUT)}
    assert inventory == set(snapshot), ('audited inventory changed',
        sorted(inventory-set(snapshot)), sorted(set(snapshot)-inventory))
    for name, expected in snapshot.items():
        assert digest(name) == expected, ('stale audit', name)
    validation = check_packages()
    proofs = set(old['proof_documents_sha256']) | {PROOF}
    artifacts = set(old['artifacts_sha256']) | set(ARTIFACTS) | {
        OLD, 'results/center_repository_audit.json', 'results/center_checkpoint_tests.log',
        'results/center_checkpoint_test_summary.json'}
    report = {
        'status': 'center_padding_checkpoint_verified',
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
        'verification_script': 'scripts/audit_center_padding_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_center_padding_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validation,
        'proved_results': [
            'For the two fixed base-nineteen heads and every positive tail count, exact block addition gives the complete two-branch finite-center update. Every finite center width, including zero, and every legal exterior digit split is allowed. The carry-block induction has no tail-count cutoff.',
            'On the tail-preserving branch, digit complement conjugates the center map G to Q(c)=s+R_m(s)+1 with s=c+R_m(c)<19^m. The stationary Q block (16,23,9) has an exact two-branch padding law; inner overflow changes only its last radial sum and the specified center term.',
            'Every actual Q growth edge Q^(6q)(C)=S^q C-prime lifts to all additional S blocks. A directed cycle would suffice for an infinite finite-seed Q orbit and an infinite base-nineteen compressed plateau. The eight earlier changing-center edges now lift to every original tail count.',
            'Every six-map growth cycle has length divisible by three. Same-center q-block returns require 3 dividing q and odd center value. Odd-width growth targets are 1 modulo 40; this filter is not applied to even-width radial centers.',
        ],
        'finite_evidence': [
            'Two independently implemented C++ arithmetic engines agree on all 2915361 radial centers through width eight, reconstructing 196 six-map growth edges. Each finite graph is acyclic with maximum edge-chain length one.',
            'The bounded solver diagnostics cover nine base-six queries and twelve base-nineteen queries. Unknown results exclude nothing; UNSAT responses without independently checked proof certificates remain diagnostics.',
        ],
        'failed_routes_and_limits': [
            'No directed growth cycle, infinite orbit of one fixed finite seed, or new ordinary Lychrel number has been established.',
            'An eighteen-map three-block return need not decompose into six-map one-block returns. Acyclic six-map graphs do not exclude longer growth mechanisms.',
            'The Q wrapper can absorb inner-domain failure. Its exact padding identity does not make the inner and wrapped source domains equivalent.',
            'The complement reduction is proved for the specified base-nineteen heads. It gives no unconstructed head embedding in other bases.',
        ],
        'remaining_questions': [
            'Find or exclude longer and wider exact Q growth cycles, starting with eighteen-map three-block returns and the derived residue restrictions.',
            'Understand image and carry restrictions strongly enough to control the changing finite center beyond bounded searches.',
            'Construct and verify analogous auxiliary-map head embeddings in other odd bases.',
            'Connect any indefinitely surviving finite-center structure to an admissible nonpalindromic outer architecture before claiming an ordinary Lychrel construction.',
        ],
        'git_diff_check_passed': audit['git_diff_check_passed'], 'errors': audit['errors'],
        'count_scope': 'Assembly rejects stale input bytes or inventories; the final independent verifier rehashes every manifest binding.',
    }
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'manifest': OUTPUT, 'tests': tests['tests_passed'],
                      'python_sources': len(audit['current_implementation_sha256']),
                      'proof_documents': len(proofs), 'artifacts': len(artifacts)}))


if __name__ == '__main__':
    main()
