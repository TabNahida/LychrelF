"""Freeze even-core research only after regression and a fresh byte audit."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path
from audit_even_core_checkpoint import previous

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/descent_checkpoint_verification.json'
OLD_SHA = '79a395d1cfb589e86dc12e09fe86cec6797fe95d7a2115785c31f82ac5c0c069'
AUDIT = 'results/even_core_repository_audit.json'
TESTS = 'results/even_core_checkpoint_test_summary.json'
OUTPUT = 'results/even_core_checkpoint_verification.json'
PROOFS = ('docs/stationary-plateau-buffers.md', 'docs/even-core-absorption.md')
ARTIFACTS = ('results/stationary_plateau_buffers_certificate.json.gz',
             'results/stationary_plateau_buffers_validation.json',
             'results/even_core_absorption_certificate.json.gz',
             'results/even_core_absorption_validation.json')
VALIDATORS = (
    ('results/stationary_plateau_buffers_validation.json',
     'stationary_plateau_buffers_independently_verified'),
    ('results/even_core_absorption_validation.json', 'passed'),
)


def read(name):
    payload = (ROOT/name).read_bytes()
    return json.loads(gzip.decompress(payload) if name.endswith('.gz') else payload)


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
    assert audit['status'] == 'even_core_repository_audit_passed' and not audit['errors']
    assert audit['git_diff_check_passed'] and audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_descent_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 1019
    assert set(audit['new_artifacts_checked']) == {Path(name).name for name in ARTIFACTS}
    assert tests['status'] == 'full_suite_passed' and tests['source_files_unchanged_during_test_run']
    assert tests['tested_implementation_sha256'] == audit['current_implementation_sha256']
    assert tests['auxiliary_sources_sha256'] == audit['auxiliary_sources_sha256']
    assert digest(tests['log']) == tests['log_sha256']

    snapshot = audit['audited_files_sha256']
    required = PROOFS+ARTIFACTS+(OLD, TESTS, tests['log'], 'README.md', 'docs/experiments.md')
    assert set(required) <= set(snapshot)
    inventory = {str(path.relative_to(ROOT)) for path in previous.repository_files()
                 if str(path.relative_to(ROOT)) not in (AUDIT, OUTPUT)}
    assert inventory == set(snapshot), ('audited inventory changed',
        sorted(inventory-set(snapshot)), sorted(set(snapshot)-inventory))
    for name, expected in snapshot.items():
        assert digest(name) == expected, ('stale audit', name)

    validation = {}
    for name, status in VALIDATORS:
        result = read(name)
        assert result['status'] == status
        assert result['preserved_non_overview_bindings'] == 1019
        validation[name] = without_hashes(result)
    buffers = read('results/stationary_plateau_buffers_certificate.json.gz')
    assert buffers['schema'] == 'stationary-plateau-buffers-v1'
    positive_bases = [4, 10, 12, 16, 18, 22, 28, 34]
    assert buffers['unbounded_finite_plateau_bases'] == positive_bases
    assert [row['base'] for row in buffers['fixed_graphs']] == list(range(3, 37))
    assert [row['base'] for row in buffers['fixed_graphs'] if row['cyclic_vertices']] == positive_bases
    assert [row['base'] for row in buffers['buffer_graphs']] == positive_bases
    for row in buffers['buffer_graphs']:
        assert row['incorrect_outputs_have_no_next_input_edge']
        assert row['prefix_pairs_lost_per_map'] == 1
        assert row['pattern'][0] <= row['base']-2
    buffer_validation = validation['results/stationary_plateau_buffers_validation.json']
    assert buffer_validation['unbounded_finite_plateau_bases'] == positive_bases
    assert [row['base'] for row in buffer_validation['fixed_graphs']] == list(range(3, 37))
    assert [row['base'] for row in buffer_validation['buffer_graphs']] == positive_bases
    for result in (buffers, buffer_validation):
        assert not result['one_fixed_finite_seed_infinite_survival_asserted']
        assert not result['ordinary_lychrel_existence_asserted']
    absorption = read('results/even_core_absorption_certificate.json.gz')
    assert absorption['schema'] == 'even-core-absorption-v1'
    assert absorption['normalized_overflowing_image_closed_under_guard_stripping']
    assert absorption['exact_two_guards_then_normalized_last_one_impossible_all_even_bases']
    assert absorption['exact_two_guard_obstruction_source_last_digit'] == 'b/2'
    assert validation['results/even_core_absorption_validation.json']['exact_two_guard_obstruction_source_last_digit'] == 'b/2'
    assert absorption['quaternary_normalized_image_one_two_absorption_excluded']
    assert absorption['quaternary_normalized_core_cycles_excluded']
    assert not absorption['quaternary_all_width_termination_asserted']
    assert not absorption['quaternary_infinite_core_orbit_asserted']
    assert not absorption['ordinary_lychrel_existence_asserted']

    proofs = set(old['proof_documents_sha256']) | set(PROOFS)
    artifacts = set(old['artifacts_sha256']) | set(ARTIFACTS) | {
        OLD, 'results/descent_repository_audit.json', 'results/descent_checkpoint_tests.log',
        'results/descent_checkpoint_test_summary.json'}
    report = {
        'status': 'even_core_checkpoint_verified',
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
        'verification_script': 'scripts/audit_even_core_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_even_core_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validation,
        'proved_results': [
            'In each base 4,10,12,16,18,22,28,34, a certified periodic radial sum word supplies finite buffers with arbitrary digit splits and finite centers. K matching outer pair sums guarantee at least K defined plateau maps, because one map retains at least K-1 matching pairs. The base-four pattern is (2,1,4), and the width-(6k+1) word (001)^k 2 (312)^k supplies at least 3k maps. Thus plateau durations are unbounded across finite seeds, including after any fixed predecessor-history depth; infinite survival of one finite seed is not asserted.',
            'Complete stationary-ray graphs in bases 3 through 36 have cycles exactly in bases 4,10,12,16,18,22,28,34. Acyclic graphs exclude stationary radial rays in this transducer sense for the other bases in that range; they do not exclude temporal or moving buffer structures.',
            'No base-four normalized core image can follow the source-digit itinerary one,two and then absorb padding. Exact inverse languages combined with closure of the overflowing-addition image under complement-padding removal exclude every normalized base-four core cycle, at every width and period. They do not prove all-width termination or exclude an infinite last-digit-one plateau.',
            'In every even base b, an absorbing step whose source last digit is b/2 cannot remove exactly two exterior pairs and leave normalized last digit one. This is the positive-last-digit absorbing branch and applies to normalized images; unrestricted raw inputs ending in zero are excluded from the claim. The carry transition calculation is valid for every even base, while separate exact language certificates check bases four and six. One absorbed pair can occur after an actual core-map image, so the odd-base mandatory-two-pair rule does not transfer unchanged.',
        ],
        'conceptual_review': 'The even-base work preserves fixed widths, actual digit-pair encoding, exact complement offsets, source restrictions, and finite-center compatibility. Plateau buffers prove arbitrarily long finite paths, which must be distinguished from an infinite orbit of one finite word. Raw-source digit restrictions cannot be composed across a normalization without accounting for complement padding.',
        'failed_routes_and_limits': [
            'The uniform plateau-bound strategy that succeeds in bases three and five cannot extend unchanged to any of the eight positive buffer bases. Their periodic boundary buffers give explicit obstructions.',
            'Even q=b/2 sources can have a defined map with zero or one absorbed pair and then fail. Endpoint restrictions alone do not imply the odd-base two-pair conclusion.',
            'Every normalized base-four core cycle is excluded, but all-width termination and an infinite last-digit-one plateau remain unresolved. Neither general even-base core termination nor a new ordinary Lychrel construction follows.',
        ],
        'remaining_questions': [
            'Find a potential or conditional absorption-growth estimate that controls long buffers in the eight positive bases without assuming a uniform plateau bound; distinguish finite base-four termination from possible infinite plateau survival.',
            'Classify the stationary-ray positive bases beyond the certified range and investigate temporal or moving buffers in bases without a stationary ray.',
            'Extend the even-base exact absorption languages to complete normalized episodes, retaining every terminal branch and padding quotient.',
            'Connect successful core dynamics to an admissible outer architecture before asserting an ordinary Lychrel construction.',
            'Continue the binary arbitrary-gap reinjection and primitive-period questions and the unresolved arithmetic suffix families.',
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
