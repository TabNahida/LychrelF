"""Bind arbitrary-width odd centers, single-critical depth, and periodic interfaces."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path

from audit_periodic_checkpoint import previous, NEW_ARTIFACTS, NEW_BINARY_ARTIFACTS, PACKAGES

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/realization_checkpoint_verification.json'
OLD_SHA = '2e2033642ad66f331ac90f3a52cf64696772d9a07ff640628d9373270e5234aa'
AUDIT = 'results/periodic_repository_audit.json'
TESTS = 'results/periodic_checkpoint_test_summary.json'
OUTPUT = 'results/periodic_checkpoint_verification.json'
PROOFS = ('docs/odd-late-center-words.md', 'docs/odd-single-critical-depth.md',
          'docs/base122-periodic-interfaces.md')
ARTIFACTS = tuple('results/'+name for name in NEW_ARTIFACTS+NEW_BINARY_ARTIFACTS)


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
            assert data['preserved_non_overview_bindings'] == 3480
            if 'checkpoint' in data:
                assert data['checkpoint'] == OLD and data['checkpoint_sha256'] == OLD_SHA
            for name, expected in data.get('source_hashes', {}).items():
                assert digest(name) == expected, (package, name)
        certificates[package] = certificate
        validations[package] = without_hashes(validation)

    centers, checked = certificates['odd_late_center_words'], validations['odd_late_center_words']
    assert centers['schema'] == 'odd-late-center-words-v1'
    assert centers['base_scope'] == 'stationary-positive b=3*2**k-1, k>=4'
    for data in (centers, checked):
        assert data['actual_first_entry_time'] == 3
        assert data['all_initial_widths'] == 'n>=2*L+1'
        assert data['every_positive_center_length_realized'] is True
        assert data['one_digit_classification_scope'] == 'the prescribed three terminal carry states'
        for field in ('global_minimum_width_asserted', 'uniform_maximum_delay_asserted',
                      'arbitrary_Q_termination_asserted', 'ordinary_lychrel_existence_asserted'):
            assert data[field] is False
    for field, expected in (('affine_cases',24), ('affine_addition_columns',1080),
                            ('unbounded_pumping_loops',12), ('one_digit_bases',7),
                            ('one_digit_candidates_checked',6089), ('literal_sources',15), ('literal_maps',45)):
        assert checked[field] == expected
    assert checked['imports_new_producer_arithmetic'] is False
    depth = certificates['odd_single_critical_depth']
    depth_check = validations['odd_single_critical_depth']
    assert depth['schema'] == 'odd-single-critical-depth-v1'
    assert depth['parameter_scope'] == 'm=64*t+r, r=3,7,...,63, integer t with m>=25'
    for data in (depth, depth_check):
        assert data['base_scope'] == 'stationary-positive odd b>=51 with q=1 and v2(b+5)=2'
        assert data['fourth_avoiding_prefix_language_empty'] is True
        assert data['entry_time_bound_conditional_on_entry'] == 3
        assert data['initial_width_scope'] == 'n>=2*L'
        for field in ('all_trajectories_enter_S_asserted', 'arbitrary_Q_termination_asserted',
                      'ordinary_lychrel_existence_asserted', 'two_critical_sites_asserted',
                      'other_valuations_asserted'):
            assert data[field] is False
    assert depth_check['unbounded_symbolic_cases'] == 32
    assert depth_check['symbolic_state_domains'] == 6720
    assert depth_check['whole_root_control_bases'] == 12
    assert depth_check['whole_root_stack_columns'] == 11098
    assert depth_check['broader_valuation_surviving_raw_columns'] == 24
    assert depth_check['imports_new_producer_arithmetic'] is False
    assert depth_check['parameter_upper_bound'] is None
    periodic = certificates['base122_periodic_interfaces']
    periodic_check = validations['base122_periodic_interfaces']
    assert periodic['schema'] == 'base122-periodic-interfaces-v1' and periodic['base'] == 122
    assert periodic['quotient_group'] == 'cyclic rotation of temporal phases'
    for field in ('all_exterior_branch_roots_included', 'all_raw_columns_included',
                  'rank_zero_return_requires_exact_image_language_L',
                  'rank_zero_return_requires_padding_rank_zero',
                  'finite_return_requires_all_p_maps_defined',
                  'finite_return_source_width_at_least_twice_radius',
                  'arbitrary_rank_return_requires_exact_image_language_L'):
        assert periodic[field] is True
    for field in ('image_language_filter_used_in_graph', 'central_closure_used_in_graph',
                  'uniform_stabilization_time_required', 'aperiodic_limits_excluded',
                  'finite_center_acceptance_inferred', 'bounds_claimed_sharp_for_actual_centers'):
        assert periodic[field] is False
    assert periodic['general_prefix_forcing_radius'] == 'h+D_p+1'
    assert periodic['infinite_orbit_first_image_rank_bound'] == 'floor((initial_width+1)/8)'
    assert periodic['periodic_limit_definition'] == 'for every R, eventually all t have equal first R radial pairs at t and t+p'
    assert periodic['stationary_spatial_word'] == [199,109,129,116,43,133,113,126]
    graph = 'results/base122_periodic_interfaces_graphs.bin.gz'
    assert periodic['graph_artifact'] == periodic_check['graph_artifact'] == graph
    for data in (periodic, validations['base122_periodic_interfaces']):
        assert data['completed_periods'] == list(range(1,10))
        assert data['arbitrary_rank_return_radius'] == '4*(r+1)+D_p+1'
        assert data['periodic_limit_exclusion_for_every_finite_seed'] is True
        for field in ('period_above_nine_excluded', 'all_width_termination_asserted',
                      'ordinary_lychrel_existence_asserted'):
            assert data[field] is False
    assert periodic['graph_artifact_sha256'] == digest(graph)
    original_report = read('results/base122_periodic_interfaces_validation.json')
    assert original_report['graph_artifact_sha256'] == digest(graph)
    assert periodic['graph_uncompressed_digest'] == {
        'algorithm': 'sha256', 'hex': sha256(gzip.decompress((ROOT/graph).read_bytes())).hexdigest()}
    counts = [(16,16,0),(32,48,1),(112,144,3),(164,288,1),(37232,37424,29),
              (33352,34240,12),(20960,21824,8),(34396,37760,5),(179392,186368,7)]
    radii = [4,4,4,4,30,13,9,6,8]
    remaining = [-1,-1,-1,-1,25,8,4,1,3]
    selected = [0,0,0,0,568,2064,1088,4288,18048]
    for data in (periodic, periodic_check):
        assert len(data['records']) == 9
        for p, (record, (vertices, edges, rank)) in enumerate(zip(data['records'],counts),1):
            assert record['period'] == p and record['vertices'] == vertices
            assert record['labelled_edges'] == edges and record['maximum_dead_rank'] == rank
            assert record['rank_zero_return_radius'] == radii[p-1]
            assert record['rank_zero_minimum_source_width'] == 2*radii[p-1]
            assert record['rank_zero_maximum_remaining_rank'] == remaining[p-1]
    for p, (record, checked) in enumerate(zip(periodic['records'],periodic_check['records']),1):
        assert record['root_count_with_multiplicity'] == 2**p
        assert record['live_root_branch_masks'] == [2**p-1]
        assert len(record['live_vertices']) == len(record['live_edges']) == 8
        assert checked['live_vertices'] == checked['live_edges'] == 8
        assert len(record['rank_zero_selected_states']) == checked['rank_zero_selected_states'] == selected[p-1]
    assert periodic_check['rank_zero_return_radii'] == radii
    assert periodic_check['maximum_dead_ranks'] == [r[2] for r in counts]
    assert periodic_check['total_quotient_vertices'] == sum(r[0] for r in counts)
    assert periodic_check['total_labelled_edges'] == sum(r[1] for r in counts)
    assert periodic_check['complete_graph_bytes_independently_reconstructed'] is True
    assert periodic_check['imports_new_producer_arithmetic'] is False
    return validations


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'periodic_repository_audit_passed'
    assert not audit['errors'] and audit['git_diff_check_passed']
    assert audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_realization_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 3480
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
        OLD, 'results/realization_repository_audit.json',
        'results/realization_checkpoint_tests.log', 'results/realization_checkpoint_test_summary.json'}
    report = {
        'status': 'periodic_checkpoint_verified',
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
        'verification_script': 'scripts/audit_periodic_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_periodic_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validations,
        'proved_results': [
            'Every stationary-positive b=3*2^k-1, k>=4 has actual first S entry at time three at every initial width n>=2L+1. The canonical terminal stack has an exact one-digit acceptance interval and affine constant-run centers at all longer widths.',
            'In every stationary-positive odd base b>=51 with exactly one critical site and v2(b+5)=2, the fourth avoiding prefix language is empty. A source of width n>=2L, if it reaches S, first enters by time three; this is sharp in an infinite dyadic subfamily.',
            'In base122, complete periodic spatial interfaces through temporal period nine force sufficiently long returning exteriors into stationary padding. The exact finite forcing bounds contradict nonincreasing padding rank for coordinatewise eventually periodic limits.',
        ],
        'finite_evidence': [
            'The single-critical checker reconstructs 32 unbounded affine cases with 6720 state-domains, twelve whole-root controls with 11098 stack-columns, and a 24-column surviving local witness explaining the higher-valuation limit.',
            'The base122 checker independently rebuilds all nine canonical graph byte streams, checks every raw labelled edge and dead-rank recurrence, and reconstructs all rotated four-column phase masks.',
            'The odd center checker verifies 24 all-parameter affine cases, 1080 columns, twelve fixed-carry pumping loops, all 6089 one-digit candidates in seven control bases, and fifteen literal sources across three bases.',
        ],
        'failed_routes_and_limits': [
            'Appending zeros inside the odd canonical center fails; maximal digits provide the required carry. The r=0 base1535 residual center terminates after 82 inner Q maps, so closure alone is not an infinite-orbit proof.',
            'The odd reset proof uses one critical site and valuation two. A higher-valuation local stack survives the same short test; this is not an actual global counterexample. Short-width boundaries remain separate.',
            'Higher-period capped base122 scouts provide no completeness or exclusion result. No all-period obstruction, general termination theorem, ordinary Lychrel number, or literature priority claim is made.',
        ],
        'remaining_questions': [
            'Classify short-width entry boundaries and extend the odd temporal obstruction to two critical sites or larger valuations.',
            'Control temporal periods beyond nine and aperiodic exteriors in the base122 mixed region.',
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


