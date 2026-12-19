"""Freeze inverse-language results only after regression and a fresh byte audit."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/padding_checkpoint_verification.json'
OLD_SHA = '17d01c35435141e04466e49ebf005b7ece1fbf76a2250e5f73ca05479b352091'
AUDIT = 'results/inverse_repository_audit.json'
TESTS = 'results/inverse_checkpoint_test_summary.json'
OUTPUT = 'results/inverse_checkpoint_verification.json'
PROOFS = (
    'docs/plateau-backward-languages.md', 'docs/binary-waiting-half-rate.md',
    'docs/binary-recovery-image.md', 'docs/suffix-dyadic-form-irreducibility.md',
)
ARTIFACTS = (
    'results/plateau_backward_languages_certificate.json.gz',
    'results/plateau_backward_languages_validation.json',
    'results/plateau_backward_language_probe.json',
    'results/binary_waiting_half_rate_certificate.json.gz',
    'results/binary_waiting_half_rate_validation.json',
    'results/binary_recovery_image_certificate.json.gz',
    'results/binary_recovery_image_validation.json',
    'results/suffix_dyadic_forms.json', 'results/suffix_dyadic_forms_validation.json',
)
VALIDATORS = (
    (ARTIFACTS[1], 'independent_plateau_backward_validation_passed'),
    (ARTIFACTS[4], 'binary_waiting_half_rate_independently_verified'),
    (ARTIFACTS[6], 'passed'),
    (ARTIFACTS[8], 'direct_dyadic_form_arithmetic_and_norm_tower_independently_verified'),
)


def read(name):
    return json.loads((ROOT/name).read_text())


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def without_hashes(value):
    if isinstance(value, dict):
        return {k: without_hashes(v) for k, v in value.items()
                if not k.endswith('sha256') and k != 'source_hashes'}
    if isinstance(value, list):
        return [without_hashes(v) for v in value]
    return value


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'inverse_repository_audit_passed' and not audit['errors']
    assert audit['git_diff_check_passed']
    assert audit['previous_padding_manifest']['bindings_checked'] == 934
    assert set(audit['new_artifacts_checked']) == {Path(name).name for name in ARTIFACTS}
    assert tests['status'] == 'full_suite_passed' and tests['source_files_unchanged_during_test_run']
    assert tests['tested_implementation_sha256'] == audit['current_implementation_sha256']
    assert tests['auxiliary_sources_sha256'] == audit['auxiliary_sources_sha256']
    assert digest(tests['log']) == tests['log_sha256']
    snapshot = audit['audited_files_sha256']
    assert set(PROOFS+ARTIFACTS+(OLD, TESTS, 'README.md', 'docs/experiments.md')) <= set(snapshot)
    for name, expected in snapshot.items():
        assert digest(name) == expected, ('stale audit', name)
    validation = {}
    for name, status in VALIDATORS:
        result = read(name)
        assert result['status'] == status
        if name != ARTIFACTS[1]:
            assert result['preserved_non_overview_bindings'] == 934
        validation[name] = without_hashes(result)
    half = read(ARTIFACTS[4])
    assert half['uniform_half_rate_proved'] and half['every_infinite_wait_eventually_normalized_periodic']
    assert not half['all_normalized_cycles_have_period_two_asserted']
    assert read(ARTIFACTS[8])['newly_excluded_all_index_forms'] == 0
    proofs = set(old['proof_documents_sha256']) | set(PROOFS)
    artifacts = set(old['artifacts_sha256']) | set(ARTIFACTS) | {
        OLD, 'results/padding_repository_audit.json', 'results/padding_checkpoint_tests.log',
        'results/padding_checkpoint_test_summary.json',
    }
    report = {
        'status': 'inverse_checkpoint_verified',
        'verified_at_utc': datetime.now(timezone.utc).isoformat(),
        'scope': 'Research progress checkpoint. The continuing Lychrel exploration goal remains active.',
        **{key: audit[key] for key in ('current_implementation_sha256', 'auxiliary_sources_sha256', 'configuration_sha256')},
        'full_test_suite': {k: v for k, v in tests.items() if k not in (
            'status', 'tested_implementation_sha256', 'auxiliary_sources_sha256', 'source_files_unchanged_during_test_run')},
        'test_summary': TESTS, 'test_summary_sha256': digest(TESTS),
        'tested_implementation_matches_current': True,
        'audited_input_bytes_rechecked_at_assembly': len(snapshot),
        'proof_documents_sha256': {name: digest(name) for name in sorted(proofs)},
        'overview_documents_sha256': {name: digest(name) for name in ('README.md', 'docs/experiments.md')},
        'artifacts_sha256': {name: digest(name) for name in sorted(artifacts)},
        'repository_audit': AUDIT, 'repository_audit_sha256': digest(AUDIT),
        'verification_script': 'scripts/audit_inverse_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_inverse_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': audit['previous_padding_manifest'],
        'independent_validation_results': validation,
        'proved_results': [
            'In every base b>=3, exact radial-sum inverse transducers recognize every fixed finite first-exit time of the physical last-digit-one compressed plateau. A universal six-state intermediate detector gives a base-independent 21-state NFA upper bound for exit after one continuation. An explicit family with arbitrarily long identical outer digit pairs has opposite next decisions despite both current continuations being defined.',
            'Every defined binary waiting prefix satisfies p(W^g(M))>=p(M)+floor((g-1)/2). Exact image/complement invariants exclude 00(10)*0, which every shortest counterexample would require. Normalized width is at most initial normalized width plus two; all infinite waits are eventually normalized-periodic. A finite run has at most 2^(m0+1) successful waits, giving a terminating exact decision procedure.',
            'The exact recovery image J=S(all finite binary middles) is a 448-state minimal partial DFA. Its necessary prefix constraint and three zero guards reduce all-width consecutive-return bounds to seven for zero waits and 51 for waiting counts in {0,1}. Every recovery output is divisible by three and every completed-return output by 24.',
            'For every canonical suffix length, positive nonsquare column discriminant, fixed integer shift, and multiplier ell=2^a with a>=1, the actual homogeneous center form is irreducible over Q. Relative norms make both c and -c nonsquares and force every quadratic extension. This excludes proper rational factors of dyadic direct forms, including higher even degrees.',
        ],
        'conceptual_reviews': {
            'nonbinary_languages': 'Exact quotient and all-base residual carry table, both finite centers, reverse composition order, and the odd/even boundary family reviewed separately from finite-base controls.',
            'half_rate': 'Root checked raw versus normalized image quantifiers, the backward invariant, every segment in the shortest-counterexample argument, the endpoint state count, deterministic normalized recurrence, parity, and the finite-run bound.',
            'recovery_image': 'Root checked image necessity, finite-center completeness, modular parity cases, parent-specific finite path bounds, initial-width allowances, and explicit incompleteness of larger-gap probes.',
            'dyadic_forms': 'Root checked exact proportionality to C_n, nonsquare c and -c, the norm tower, real-root degree descent, no root at infinity, and the scope of the non-dyadic reducible control.',
        },
        'failed_routes_and_limits': [
            'Direct temporal unrolling and least backward closure hit unchanged automaton caps; the finite complement-of-two-wait-image invariant supplies the uniform binary theorem instead.',
            'Nonbinary exit languages remain nonempty at all completed diagnostic delays; later delays hit an unchanged 20000-state cap. No eventual emptiness or infinite survival follows.',
            'Recovery-image graphs for gaps {0,1,2} and {0,1,2,3} stop at 1125 and 1004 admitted candidates beyond the unchanged1000 cap. Full prefix-domain inversion also remains incomplete.',
            'No new seven-edge form is excluded;204058308 remain unresolved. A nonsplit multiplier-six form does factor, so the dyadic restriction is essential.',
        ],
        'remaining_questions': [
            'Classify primitive normalized binary waiting periods greater than two and use the bounded normalized dynamics to analyze resets and reinjection.',
            'Combine exact recovery languages with half-rate guard growth to handle completed returns with larger or unbounded waiting gaps.',
            'Transfer regular forbidden-pattern invariants to nonbinary plateau histories; the all-base boundary family shows that a fixed outer window alone is insufficient.',
            'Investigate useful non-dyadic direct-form factorizations or other arithmetic reductions for unresolved nonsplit suffix columns.',
            'Continue other-base ordinary Lychrel constructions; this checkpoint supplies no new ordinary existence or decimal proof.',
        ],
        'git_diff_check_passed': audit['git_diff_check_passed'], 'errors': audit['errors'],
        'count_scope': 'Audit inventory precedes final manifest; final independent rehash checks every resulting manifest binding.',
    }
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'manifest': OUTPUT, 'tests': tests['tests_passed'],
                      'python_sources': len(audit['current_implementation_sha256']),
                      'proof_documents': len(proofs), 'artifacts': len(artifacts)}))


if __name__ == '__main__':
    main()
