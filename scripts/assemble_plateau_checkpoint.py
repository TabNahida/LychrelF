"""Freeze plateau results only after regression and a fresh complete byte audit."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path

from audit_plateau_checkpoint import previous

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/inverse_checkpoint_verification.json'
OLD_SHA = '6dc3a139318a1b4435ace383c72c31e5fd853de2331c6a9cb2e06b928c7bc33c'
AUDIT = 'results/plateau_repository_audit.json'
TESTS = 'results/plateau_checkpoint_test_summary.json'
OUTPUT = 'results/plateau_checkpoint_verification.json'
PROOFS = (
    'docs/plateau-boundary-termination.md', 'docs/binary-waiting-periods.md',
    'docs/suffix-even-factor-classification.md',
    'docs/binary-long-gap-reinjection.md',
)
ARTIFACTS = (
    'results/plateau_boundary_termination_certificate.json.gz',
    'results/plateau_boundary_termination_validation.json',
    'results/plateau_forward_image_probe.json',
    'results/binary_waiting_periods_certificate.json.gz',
    'results/binary_waiting_periods_validation.json',
    'results/suffix_even_factors.json', 'results/suffix_even_factors_validation.json',
    'results/binary_long_gap_reinjection_certificate.json.gz',
    'results/binary_long_gap_reinjection_validation.json',
)
VALIDATORS = (
    ('results/plateau_boundary_termination_validation.json',
     'plateau_boundary_termination_independently_verified'),
    ('results/binary_waiting_periods_validation.json',
     'binary_waiting_period_six_and_cycle_band_independently_verified'),
    ('results/suffix_even_factors_validation.json',
     'all_even_factor_reduction_and_bounds_independently_verified'),
    ('results/binary_long_gap_reinjection_validation.json', 'passed'),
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
    assert audit['status'] == 'plateau_repository_audit_passed' and not audit['errors']
    assert audit['git_diff_check_passed'] and audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_inverse_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 968
    assert set(audit['new_artifacts_checked']) == {Path(name).name for name in ARTIFACTS}
    assert tests['status'] == 'full_suite_passed' and tests['source_files_unchanged_during_test_run']
    assert tests['tested_implementation_sha256'] == audit['current_implementation_sha256']
    assert tests['auxiliary_sources_sha256'] == audit['auxiliary_sources_sha256']
    assert digest(tests['log']) == tests['log_sha256']

    snapshot = audit['audited_files_sha256']
    required = PROOFS+ARTIFACTS+(OLD, TESTS, tests['log'], 'README.md', 'docs/experiments.md')
    assert set(required) <= set(snapshot)
    current_names = {str(path.relative_to(ROOT)) for path in previous.repository_files()
                     if str(path.relative_to(ROOT)) not in (AUDIT, OUTPUT)}
    assert current_names == set(snapshot), ('audit inventory changed',
        sorted(current_names-set(snapshot)), sorted(set(snapshot)-current_names))
    for name, expected in snapshot.items():
        assert digest(name) == expected, ('stale audit', name)

    validation = {}
    for name, status in VALIDATORS:
        result = read(name)
        assert result['status'] == status and result['preserved_non_overview_bindings'] == 968
        validation[name] = without_hashes(result)
    plateau = read('results/plateau_boundary_termination_validation.json')
    assert plateau['all_width_plateau_termination_bases'] == [3, 5]
    assert [(row['base'], row['all_width_step_bound']) for row in plateau['batches']
            if row['status'] == 'empty_recurrent_core'] == [(3, 17), (5, 14)]
    assert not plateau['ordinary_reverse_add_termination_asserted']
    periods = read('results/binary_waiting_periods_validation.json')
    assert periods['primitive_period_six_excluded'] and periods['least_unexcluded_primitive_period'] == 8
    assert not periods['all_primitive_periods_greater_than_two_excluded']
    arithmetic = read('results/suffix_even_factors_validation.json')
    assert arithmetic['newly_excluded_all_index_forms'] == 0
    assert arithmetic['remaining_unresolved_seven_edge_forms'] == 204058308

    proofs = set(old['proof_documents_sha256']) | set(PROOFS)
    artifacts = set(old['artifacts_sha256']) | set(ARTIFACTS) | {
        OLD, 'results/inverse_repository_audit.json', 'results/inverse_checkpoint_tests.log',
        'results/inverse_checkpoint_test_summary.json',
    }
    report = {
        'status': 'plateau_checkpoint_verified',
        'verified_at_utc': datetime.now(timezone.utc).isoformat(),
        'scope': 'Research progress checkpoint. The continuing Lychrel exploration goal remains active.',
        **{key: audit[key] for key in ('current_implementation_sha256', 'auxiliary_sources_sha256', 'configuration_sha256')},
        'full_test_suite': {k: v for k, v in tests.items() if k not in (
            'status', 'tested_implementation_sha256', 'auxiliary_sources_sha256', 'source_files_unchanged_during_test_run')},
        'test_summary': TESTS, 'test_summary_sha256': digest(TESTS),
        'tested_implementation_matches_current': True,
        'audited_input_bytes_rechecked_at_assembly': len(snapshot),
        'audited_inventory_matches_current': True,
        'proof_documents_sha256': {name: digest(name) for name in sorted(proofs)},
        'overview_documents_sha256': {name: digest(name) for name in ('README.md', 'docs/experiments.md')},
        'artifacts_sha256': {name: digest(name) for name in sorted(artifacts)},
        'repository_audit': AUDIT, 'repository_audit_sha256': digest(AUDIT),
        'verification_script': 'scripts/audit_plateau_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_plateau_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validation,
        'proved_results': [
            'Every fixed-width last-digit-one compressed plateau has at most 17 successful continuations in base three and at most 14 in base five. Complete necessary boundary graphs, F0 image prefixes, and parent-specific component bounds prove the result for arbitrary widths; every short input is checked independently. These bounds are not asserted sharp and do not establish ordinary reverse-and-add termination.',
            'Every normalized binary waiting cycle of minimum width m stays within widths m through m+2, absorbs only zero or one padding pair per step, and has primitive period at most 2*(2^(m-1)+(-1)^m)/3. The complete six-core-step return language equals the two-core-step return language, excluding primitive waiting period six at all widths. The least unexcluded longer primitive period is eight.',
            'For every canonical suffix length with positive nonsquare column discriminant, an even direct form with multiplier ell=2h and integer shift delta is reducible over Q exactly when an odd prime p divides both h and delta and P_p(q)=w has a rational root. Through length eight every such progression is already forbidden modulo three. At arbitrary lengths each factorization supplies an explicit index bound; the length-nine quintic control gives 7205*2^(J/5-3)<=16051*B.',
            'Every defined binary P1 image has endpoint-one normalization, is closed under adding or removing E pairs, and permits the next L0. For a P1 image M completing g waits and recovery, g>=3, the output has at least p(M)+max(4,floor(g/2)+2) symmetric zero guards. Ten guards force the complete visible prefix and nine do not, even inside the exact recovery image. A completed return with at least 16 waits therefore forces the next prefix to succeed. Removing output zero guards leaves width at most the full input width plus 13, independently of the finite waiting count.',
        ],
        'conceptual_reviews': {
            'plateau_bounds': 'Independent review checked the relaxed carry relation, the F0 source-width threshold, projection inside a fixed parent SCC, recursive path distances, the immediate empty-word exit, and the distinction between plateau exit and ordinary termination.',
            'waiting_periods': 'The finite-center transducer and complete inclusion product distinguish an all-width fixed-period exclusion from an arbitrary-period classification. Three-width cycle bands and checksum counts give the separate general period bound.',
            'even_factors': 'Root checked exact form degree descent, the prime-binomial norm tower, split-two valuation forcing the shift, involution descent to rational roots, denominator uniqueness, coprimality, and the integer bound.',
            'long_gap_reinjection': 'The argument retains exact P1-image domains and normalization closure, finite-center inverse semantics, all central carries in the ten-guard prefix relation, and the distinction between full input width and zero-stripped core width. Reinjection does not imply palindrome avoidance or infinitely many completed returns.',
        },
        'failed_routes_and_limits': [
            'Full forward plateau images hit the unchanged 20000-state cap. Necessary image prefixes suffice for the completed base-three and base-five proofs; every other saved base stops at the unchanged 1000-candidate cap, with no infinite or termination claim.',
            'The fixed-width binary waiting map is neither globally increasing nor decreasing and is not idempotent. The period-six theorem leaves all even primitive periods from eight onward unresolved.',
            'No new all-index seven-edge suffix form is excluded; 204058308 remain unresolved. Length-nine quintic support and digit feasibility have not been classified.',
            'Endpoint-one recovery images did not improve the frozen recovery language, and larger direct padding inversions reached unchanged caps. The compact P1-specific three-wait inclusion gives the uniform long-gap bound; arbitrary-gap return exclusion and a uniform bound on waiting gaps remain open.',
        ],
        'remaining_questions': [
            'Control transitions after nonbinary plateau exits and connect the base-three and base-five bounds to a larger invariant.',
            'Find stronger exact image restrictions or symbolic refinements for the capped nonbinary bases without increasing search limits.',
            'Resolve whether every normalized binary waiting cycle has period two, using the three-width band and fixed-width return map.',
            'Combine long-gap reinjection with the finite small-gap return bounds while distinguishing a new completed return from an infinite waiting phase.',
            'Use the exact even-factor reduction and index bounds on supported longer suffix structures, or find arithmetic bounds that work for irreducible direct forms.',
            'Continue other-base ordinary Lychrel constructions; this checkpoint supplies no new ordinary existence or decimal proof.',
        ],
        'git_diff_check_passed': audit['git_diff_check_passed'], 'errors': audit['errors'],
        'count_scope': 'Audit inventory precedes final manifest; assembly rejects changed bytes or added or removed input files, and final independent rehash checks every resulting manifest binding.',
    }
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'manifest': OUTPUT, 'tests': tests['tests_passed'],
                      'python_sources': len(audit['current_implementation_sha256']),
                      'proof_documents': len(proofs), 'artifacts': len(artifacts)}))


if __name__ == '__main__':
    main()
