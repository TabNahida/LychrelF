"""Bind odd interval pulses and stronger base-122 spatial constraints."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path

from audit_spatial_checkpoint import previous, NEW_ARTIFACTS, PACKAGES

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/entry_checkpoint_verification.json'
OLD_SHA = 'c4ef5fce7d7a50c4eea17a3922cbeb9cc162b4e0a29446c228b8e4ade7b4f979'
AUDIT = 'results/spatial_repository_audit.json'
TESTS = 'results/spatial_checkpoint_test_summary.json'
OUTPUT = 'results/spatial_checkpoint_verification.json'
PROOFS = ('docs/odd-interval-pulses.md', 'docs/base122-ancestral-region.md',
          'docs/base122-narrow-sharp.md')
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
    """Require current independent evidence and the exact proved scope."""
    validations, certificates = {}, {}
    for package in PACKAGES:
        filename = 'results/'+package+'_certificate.json.gz'
        certificate = read(filename)
        validation = read('results/'+package+'_validation.json')
        assert validation['status'] == package+'_independently_verified'
        assert validation['certificate'] == filename
        assert validation['certificate_sha256'] == digest(filename)
        assert certificate['checkpoint'] == OLD and certificate['checkpoint_sha256'] == OLD_SHA
        for data in (certificate, validation):
            assert data['preserved_non_overview_bindings'] == 3350
            if 'checkpoint' in data:
                assert data['checkpoint'] == OLD and data['checkpoint_sha256'] == OLD_SHA
            for name, expected in data.get('source_hashes', {}).items():
                assert digest(name) == expected, (package, name)
        certificates[package] = certificate
        validations[package] = without_hashes(validation)

    odd, checked = certificates['odd_interval_pulses'], validations['odd_interval_pulses']
    assert odd['schema'] == 'odd-interval-pulses-v1'
    assert odd['base_scope'] == 'all stationary-positive odd b>5'
    assert odd['projected_intermediate_cardinality'] == '(v2(b+5)+1)^q, q<=2'
    assert odd['maximum_nonstationary_changed_positions'] == 4
    for field in ('finite_center_realizability_asserted', 'uniform_temporal_entry_bound_asserted',
                  'arbitrary_Q_termination_asserted', 'ordinary_lychrel_existence_asserted'):
        assert odd[field] is False
    for field, expected in (('control_bases',662), ('critical_control_bases',78),
                            ('projected_patterns_and_constructed_paths',955),
                            ('saved_projected_language_nodes',154997),
                            ('unbounded_excluded_systems',758)):
        assert checked[field] == expected

    region, checked = certificates['base122_ancestral_region'], validations['base122_ancestral_region']
    assert region['schema'] == 'base122-ancestral-region-v1'
    for field, expected in (('minimum_initial_width',8), ('first_region_entry_bound',20),
                            ('total_entry_bound',25), ('eventual_two_pair_vertices',9260),
                            ('eventual_adaptive_vertices',16350)):
        assert region[field] == expected
    assert region['fixed_prefix_ancestry_saturates_at_pair_length'] is True
    for field in ('finite_center_acceptance_inferred', 'all_width_termination_asserted',
                  'ordinary_lychrel_existence_asserted'):
        assert region[field] is False and checked[field] is False
    for field, expected in (('two_pair_vertices',12949), ('two_pair_recurrent_vertices',9268),
                            ('two_pair_entry_maps',3), ('adaptive_vertices',17996),
                            ('adaptive_endpoints',101792), ('adaptive_expansions',278),
                            ('adaptive_filtered_endpoints',101540), ('adaptive_filtered_edges',38536),
                            ('adaptive_recurrent_vertices',16350), ('adaptive_recurrent_edges',36924),
                            ('adaptive_infinite_path_vertices',17437), ('adaptive_entry_maps',2),
                            ('total_entry_bound',25), ('eventual_two_pair_vertices',9260)):
        assert checked[field] == expected
    assert checked['eventual_branch_bounds'] == [10,7]
    assert checked['new_producer_arithmetic_imported'] is False

    sharp, checked = certificates['base122_narrow_sharp'], validations['base122_narrow_sharp']
    assert sharp['schema'] == 'base122-narrow-sharp-v1'
    assert sharp['target_run'] == 25
    assert sharp['all_width_rank_zero_bound'] == '24+max(0,8-n)'
    for data in (sharp, checked):
        assert data['minimum_width'] == 8 and data['maximum_consecutive_narrow_maps'] == 24
        for field in ('requires_exact_image_language_L','requires_rank_zero','bound_sharp'):
            assert data[field] is True
        for field in ('all_width_termination_asserted','ordinary_lychrel_existence_asserted'):
            assert data[field] is False
    assert sharp['arbitrary_quotient_paths_asserted_realizable'] is False
    assert sharp['uses_solver_unsat_as_proof'] is False
    assert checked['new_producer_arithmetic_imported'] is False
    assert checked['exclusions'] == {
        'starting_heads':2,'frontier_sizes':[[1,1,2,3,5,10,20,40,0],[1,2,3,5,10,20,40,0]],
        'word_occurrences':163,'complete_endpoint_occurrences':652}
    assert checked['literal_maps_replayed'] == 70 and checked['literal_states_replayed'] == 71
    assert checked['sharp_initial_narrow_run'] == 24 and checked['full_broad_lifetime'] == 70
    return validations


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'spatial_repository_audit_passed'
    assert not audit['errors'] and audit['git_diff_check_passed']
    assert audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_entry_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 3350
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
        OLD, 'results/entry_repository_audit.json',
        'results/entry_checkpoint_tests.log', 'results/entry_checkpoint_test_summary.json'}
    report = {
        'status': 'spatial_checkpoint_verified',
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
        'verification_script': 'scripts/audit_spatial_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_spatial_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validations,
        'proved_results': [
            'In every stationary-positive odd base b>5, the intermediate words W1 in necessary chains W2->W1->S are exactly independent alternating intervals ending at critical sites. Their count is (v2(b+5)+1)^q with q<=2; every word changes at most four reference symbols.',
            'A hypothetical infinite base-122 broad orbit starting in L with U-rank zero and width at least eight enters a 16350-class adaptive spatial region by map25. Its two-pair projection has9260 words, compared with12949 L-compatible two-pair words allowed by the preceding region.',
            'An l-pair exterior inverse frontier cannot distinguish ancestry depths d>=l. This saturation concerns necessary prefixes; full finite-center inverse languages do not thereby stabilize.',
            'Base-122 L, U-rank-zero sources of width at least eight have at most24 consecutive narrow maps, a sharp actual bound. The corollary for arbitrary initial width n is24+max(0,8-n), without a sharpness claim at every smaller width.',
        ],
        'finite_evidence': [
            'The odd checker reconstructs662 favorable-base controls, including78 critical cases,955 exact patterns and constructed carry paths, and154997 saved projected-language nodes. Separate unbounded integer engines exclude758 local violation systems.',
            'Independent forward columns, delayed inverse streams and SCC/rank algorithms reconstruct the base-122 two-pair and adaptive graphs, including101792 adaptive carry endpoints and278 one-pair expansions. The final filtered graph has38536 branch-labelled edges and one16350-state cyclic component.',
            'Independent sharp-bound reconstruction checks163 full-word occurrences and652 complete carry-labelled endpoints. Both possible25-run heads vanish by times8 and7 respectively. All71 states and70 broad maps of the actual24-step sharp witness are replayed.',
        ],
        'failed_routes_and_limits': [
            'Odd isolated single-site pulses do not cover b=3 modulo4; critical bases51 and75 require intervals of lengths3 and4. Base2555 supplies length9. The classification gives necessary paths, not uniform temporal entry or actual finite-center closure.',
            'Ancestry filtering alone leaves the old404-state recurrent component unchanged. Selective spatial refinement excludes3689 comparable two-pair words, but mixed-branch cycles remain necessary candidates.',
            'Unpruned four-pair forward scouts exceeded100000-word caps, and a temporal integer-constraint rectangle was interrupted without a solver result. Neither is a theorem premise; the complete rank-filtered finite enumeration proves the24-step bound.',
            'No arbitrary broad or Q termination theorem, new ordinary Lychrel number, graph-path realizability assertion, or literature novelty claim is made.',
        ],
        'remaining_questions': [
            'Analyze deeper predecessors of the explicit odd interval words, especially b=3 modulo4, while retaining the known actual base51 and767 entry delays and exact finite central boundaries.',
            'Refine the surviving base-122 mixed region across more coordinates or actual finite-center constraints; increasing inverse depth alone at the same fixed prefix length cannot add another exterior exclusion.',
            'Seek constructive correlated center returns in other compatible bases such as26 and resolve remaining raw-core persistence structures.',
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


