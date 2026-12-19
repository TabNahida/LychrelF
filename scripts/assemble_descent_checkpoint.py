"""Freeze all-width odd-base core descent after regression and a fresh byte audit."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
from audit_descent_checkpoint import previous

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/plateau_checkpoint_verification.json'
OLD_SHA = '02f3b767c711ae1482ba1a0ce43af31790eada37f6c5661e9b915362bc3b93df'
AUDIT = 'results/descent_repository_audit.json'
TESTS = 'results/descent_checkpoint_test_summary.json'
OUTPUT = 'results/descent_checkpoint_verification.json'
PROOF = 'docs/odd-core-descent.md'
ARTIFACTS = ('results/odd_core_descent_certificate.json.gz',
             'results/odd_core_descent_validation.json', 'results/odd_core_descent_probe.json')


def read(name):
    return json.loads((ROOT/name).read_text())


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def without_hashes(value):
    if isinstance(value, dict):
        return {k: without_hashes(v) for k, v in value.items() if not k.endswith('sha256') and k != 'source_hashes'}
    if isinstance(value, list):
        return [without_hashes(v) for v in value]
    return value


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'descent_repository_audit_passed' and not audit['errors']
    assert audit['git_diff_check_passed'] and audit['inherited_audit_module_globals_unchanged']
    assert audit['previous_plateau_manifest']['bindings_checked'] == 1003
    assert set(audit['new_artifacts_checked']) == {Path(name).name for name in ARTIFACTS}
    assert tests['status'] == 'full_suite_passed' and tests['source_files_unchanged_during_test_run']
    assert tests['tested_implementation_sha256'] == audit['current_implementation_sha256']
    assert tests['auxiliary_sources_sha256'] == audit['auxiliary_sources_sha256']
    assert digest(tests['log']) == tests['log_sha256']
    snapshot = audit['audited_files_sha256']
    assert set((PROOF, OLD, TESTS, tests['log'], 'README.md', 'docs/experiments.md')+ARTIFACTS) <= set(snapshot)
    inventory = {str(p.relative_to(ROOT)) for p in previous.repository_files()
                 if str(p.relative_to(ROOT)) not in (AUDIT, OUTPUT)}
    assert inventory == set(snapshot), 'audited inventory changed'
    for name, expected in snapshot.items():
        assert digest(name) == expected, ('stale audit', name)
    validation = read(ARTIFACTS[1])
    assert validation['status'] == 'odd_core_descent_independently_verified'
    assert validation['preserved_non_overview_bindings'] == 1003
    assert validation['all_width_core_termination_bases'] == [3, 5]
    assert validation['successful_step_bound_coefficients'] == {'3': 11, '5': 13}
    assert not validation['ordinary_reverse_add_termination_asserted']
    assert [b['all_width_plateau_bound'] for b in validation['plateau_bounds']] == [9, 8]
    assert len(validation['guard_implications']) == 8
    probe = read(ARTIFACTS[2])
    assert probe['state_cap'] == 20000 and not probe['incomplete_batches_used_as_empty_languages']
    assert [b['status'] for b in probe['batches']] == ['state_cap_incomplete']*2
    proofs = set(old['proof_documents_sha256']) | {PROOF}
    artifacts = set(old['artifacts_sha256']) | set(ARTIFACTS) | {
        OLD, 'results/plateau_repository_audit.json', 'results/plateau_checkpoint_tests.log',
        'results/plateau_checkpoint_test_summary.json'}
    report = {
        'status': 'descent_checkpoint_verified', 'verified_at_utc': datetime.now(timezone.utc).isoformat(),
        'scope': 'Research progress checkpoint. The continuing Lychrel exploration goal remains active.',
        **{key: audit[key] for key in ('current_implementation_sha256', 'auxiliary_sources_sha256', 'configuration_sha256')},
        'full_test_suite': {k: v for k, v in tests.items() if k not in (
            'status', 'tested_implementation_sha256', 'auxiliary_sources_sha256', 'source_files_unchanged_during_test_run')},
        'test_summary': TESTS, 'test_summary_sha256': digest(TESTS),
        'tested_implementation_matches_current': True,
        'audited_input_bytes_rechecked_at_assembly': len(snapshot), 'audited_inventory_matches_current': True,
        'proof_documents_sha256': {name: digest(name) for name in sorted(proofs)},
        'overview_documents_sha256': {name: digest(name) for name in ('README.md', 'docs/experiments.md')},
        'artifacts_sha256': {name: digest(name) for name in sorted(artifacts)},
        'repository_audit': AUDIT, 'repository_audit_sha256': digest(AUDIT),
        'verification_script': 'scripts/audit_descent_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_descent_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': audit['previous_plateau_manifest'],
        'independent_validation_results': {ARTIFACTS[1]: without_hashes(validation)},
        'proved_results': [
            'In bases three and five every finite-width orbit of the specified partial raw core map terminates, equivalently after normalization. The respective numbers of successful maps from initial width n are at most 11*(n+1) and 13*(n+1). Thus no normalized core cycle of any period exists in either base. Ordinary reverse-and-add termination is not asserted.',
            'Necessary radial plateau-output languages and hybrid boundary graphs sharpen the all-width last-digit-one plateau bounds to nine in base three and eight in base five. All complete graphs remain within the inherited 1000-candidate cap.',
            'Exact inverse core languages prove mandatory absorption counts after short digit itineraries. In base five, a plateau with at least one continuation cannot next absorb exactly five pairs and return immediately to last digit one. This excludes the only extra long-plateau branch needed for strict descent.',
            'In every odd base, a defined core step from a normalized image whose last digit is (b+1)/2 removes at least two exterior pairs. The proof keeps both inward carries and handles short finite centers. Its base-three and base-five instances also have independent complete language certificates.',
        ],
        'conceptual_review': 'The complement compiler retains leading zeroes and explicit finite centers. Prepending zero is inverted with one pending high digit. Every source restriction is imposed before minimization. The plateau proof excludes a single self edge by its empty deeper lift. The block partition handles every output last digit, terminal unfinished blocks, nonempty normalized images, and the first unrestricted step. All-width statements follow from the proof and complete automata, not from the finite lifetime census.',
        'failed_routes_and_limits': [
            'Immediate failure after a plateau exit is false: the saved ternary and quinary witnesses return to last digit one at smaller widths.',
            'The padding-invariant scalar J can move in either direction even on endpoint/checksum candidates.',
            'Stronger unstructured guard inversions reach the unchanged head or subset caps. They are recorded as incomplete and are not premises of the proof.',
            'This theorem rules out this partial core architecture in bases three and five. It does not classify ordinary Lychrel numbers in those bases, every odd base, or the decimal problem.',
        ],
        'remaining_questions': [
            'Transfer the exact complement inverse compiler and width-descent method to other bases, beginning with small even bases whose endpoint absorption rule differs.',
            'Find image invariants that bound or classify plateaus in bases where the present boundary method remains incomplete.',
            'Seek positive ordinary Lychrel constructions through other core architectures or the remaining supported all-base suffix families.',
            'Continue the binary arbitrary-gap reinjection and primitive-period classification questions from the preceding checkpoint.',
        ],
        'git_diff_check_passed': audit['git_diff_check_passed'], 'errors': audit['errors'],
        'count_scope': 'Assembly rejects stale input bytes or inventories. Final independent rehash verifies every resulting manifest binding.',
    }
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'manifest': OUTPUT, 'tests': tests['tests_passed'],
                      'python_sources': len(audit['current_implementation_sha256']),
                      'proof_documents': len(proofs), 'artifacts': len(artifacts)}))

if __name__ == '__main__':
    main()
