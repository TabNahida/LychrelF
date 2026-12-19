"""Bind actual interval centers, late critical chains, and branch-density constraints."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path

from audit_realization_checkpoint import previous, NEW_ARTIFACTS, PACKAGES

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/spatial_checkpoint_verification.json'
OLD_SHA = '7f795005548805b0668efddf4977f02bd1b93d4664380b85ca289382b26c67d1'
AUDIT = 'results/realization_repository_audit.json'
TESTS = 'results/realization_checkpoint_test_summary.json'
OUTPUT = 'results/realization_checkpoint_verification.json'
PROOFS = ('docs/odd-interval-centers.md', 'docs/base122-branch-density.md',
          'docs/base1535-growth.md', 'docs/odd-late-critical.md')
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
            assert data['preserved_non_overview_bindings'] == 3408
            if 'checkpoint' in data:
                assert data['checkpoint'] == OLD and data['checkpoint_sha256'] == OLD_SHA
            for name, expected in data.get('source_hashes', {}).items():
                assert digest(name) == expected, (package, name)
        certificates[package] = certificate
        validations[package] = without_hashes(validation)

    centers, checked = certificates['odd_interval_centers'], validations['odd_interval_centers']
    assert centers['schema'] == 'odd-interval-centers-v1'
    assert centers['base_scope'] == 'all stationary-positive odd b>5'
    assert centers['minimum_width'] == '2L+(m*sum(interval_lengths) mod 2)'
    assert centers['finite_interval_realizability_asserted'] is True
    assert centers['nonstationary_first_entry_time'] == 2
    assert centers['short_boundary'] == 'finite Pre_(2L-1)(Pre(S)) is empty'
    for field in ('uniform_temporal_entry_bound_asserted', 'arbitrary_Q_termination_asserted',
                  'infinite_finite_center_orbit_asserted', 'ordinary_lychrel_existence_asserted'):
        assert centers[field] is False
    for field, expected in (('control_bases',662), ('interval_patterns',955),
                            ('odd_width_witnesses',955), ('even_width_witnesses',863),
                            ('nonstationary_two_map_patterns',293), ('symbolic_center_cases',6)):
        assert checked[field] == expected
    assert checked['imports_new_producer_arithmetic'] is False
    assert checked['large_family_root_cycles_enumerated'] is False

    density, checked = certificates['base122_branch_density'], validations['base122_branch_density']
    assert density['schema'] == 'base122-branch-density-v1'
    assert density['lower_finite_window'] == '8*N1 >= T-10+floor(T/85)'
    assert density['upper_finite_window'] == '8*N1 <= 7*T+7-floor(T/27)'
    for field, expected in (('minimum_initial_width',8), ('minimum_width_for_spatial_argument',12),
                            ('window_start_time',25)):
        assert density[field] == expected
    for field in ('requires_all_window_vertices_in_recurrent_region', 'requires_exact_image_language_L',
                  'requires_rank_zero', 'requires_window_start_in_A3'):
        assert density[field] is True
    for data in (density, checked):
        for field in ('bounds_claimed_sharp', 'finite_center_acceptance_inferred',
                      'all_width_termination_asserted', 'ordinary_lychrel_existence_asserted'):
            assert data[field] is False
    assert checked['recurrent_vertices'] == 16350 and checked['recurrent_edges'] == 36924
    assert checked['lower_narrow_density'] == [43,340] and checked['upper_narrow_density'] == [47,54]
    assert checked['maximum_spatial_pair_depth'] == 6
    assert checked['new_producer_arithmetic_imported'] is False
    assert [row['maximum_tight_run'] for row in checked['records']] == [84,26]

    growth, checked = certificates['base1535_growth'], validations['base1535_growth']
    assert growth['schema'] == 'base1535-growth-v1'
    assert growth['depth_theorem'] == 'S-depth k>=1 implies n>=720+717*(k-1)'
    assert growth['minimum_width_realizing_first_S_entry_at_time_three'] == 720
    assert growth['width719_necessary_basin_boundary_is_not_realized_by_S_entry'] is True
    for data in (growth, checked):
        assert data['proved_minimum_initial_width'] == 720 and data['sharp_entry_delay'] == 3
        assert data['sharp_at_every_width_at_least_720'] is True
        assert data['mixed_block_count_growth_cycles_excluded'] is True
        assert data['arbitrary_Q_orbit_termination_asserted'] is False
        assert data['ordinary_lychrel_existence_asserted'] is False
    assert growth['all_critical_odd_bases_without_base_bound_asserted'] is False
    assert checked['minimum_width_decrease_per_stripping'] == 717
    assert checked['imports_producer_arithmetic'] is False and checked['literal_controls'] == 11
    assert [row['maps'] for row in checked['exact_width719_entry_exclusions']] == [1,2,3,4]
    assert all(row['exact_source_count'] == 0 for row in checked['exact_width719_entry_exclusions'])
    assert checked['family']['unary_layer_sizes'] == [8,64,64,64,64]
    assert checked['family']['unary_fixed_point_begins_at_pair_count'] == 3

    late, checked = certificates['odd_late_critical'], validations['odd_late_critical']
    assert late['schema'] == 'odd-late-critical-v1'
    assert late['uniform_construction_scope'] == 'all k>=3 for which b=3*2**k-1 is stationary-positive'
    assert late['family']['exponent_family'] == 'k=360*r+9, r>=0'
    assert late['family']['base_family'] == 'b=3*2**(360*r+9)-1'
    assert late['family']['critical_site_count'] == 1
    assert late['family']['valuation_b_plus_5'] == 2
    assert late['family']['third_avoiding_prefix_language_nonempty'] is True
    assert late['family']['actual_finite_first_entry_at_time_three'] is True
    assert [row['exponent'] for row in late['local_controls']] == list(range(3,129))
    assert [row['base'] for row in late['complete_controls']] == [767,1535,3071,49151]
    assert all(row['all_three_source_words_nonstationary'] for row in late['complete_controls'])
    assert checked['local_exponents'] == 126 and checked['complete_bases'] == 4
    assert checked['local_raw_columns'] == 17514 and checked['complete_raw_columns'] == 11502
    assert late['finite_center_scope'] == 'all k>=4 for which b=3*2**k-1 is stationary-positive'
    assert [row['exponent'] for row in late['finite_center_controls']] == list(range(4,130))
    assert [row['exponent'] for row in late['literal_finite_controls']] == [8,9,10]
    for field, expected in (('finite_center_exponents',126), ('finite_center_raw_columns',504),
                            ('literal_finite_bases',3), ('literal_finite_maps',9)):
        assert checked[field] == expected
    for data in (late, checked):
        assert data['finite_center_closure_asserted'] is True
        assert data['finite_first_entry_time'] == 3 and data['finite_source_width'] == '2*L+2'
        for field in ('minimum_realizing_width_asserted', 'uniform_maximum_entry_delay_asserted',
                      'ordinary_lychrel_existence_asserted'):
            assert data[field] is False
    assert late['finite_sampling_used_as_uniform_proof'] is False
    return validations


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'realization_repository_audit_passed'
    assert not audit['errors'] and audit['git_diff_check_passed']
    assert audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_spatial_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 3408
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
        OLD, 'results/spatial_repository_audit.json',
        'results/spatial_checkpoint_tests.log', 'results/spatial_checkpoint_test_summary.json'}
    report = {
        'status': 'realization_checkpoint_verified',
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
        'verification_script': 'scripts/audit_realization_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_realization_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validations,
        'proved_results': [
            'Every interval intermediate in every stationary-positive odd base b>5 has an actual two-map finite realization. Its exact minimum initial width is 2L+(m*sum(interval_lengths) mod 2), and every nonstationary pattern first enters S at time 2 in the construction.',
            'The explicit family b=5*2^(24r+9)-5 has actual finite intermediate intervals of unbounded length 24r+9. This is a two-map existence theorem, not an infinite orbit.',
            'In base 1535, S-depth k>=1 at any defined time requires initial width n>=720+717*(k-1). A fixed 360-pair word surrounding any number of zero digits gives sharp first-entry delay 3 at every n>=720.',
            'For every stationary-positive b=3*2^k-1 with k>=4, a late critical pulse has an explicit actual finite realization with first S entry at time 3 and initial width 2L+2. The infinite positive subfamily k=360r+9 has exactly one critical site. No uniform maximum delay or minimum width for the full family is inferred.',
            'For the stated hypothetical infinite base 122 L rank-zero orbit, narrow liminf/limsup densities lie between 43/340 and 47/54. Eligible finite windows satisfy T-10+floor(T/85)<=8*N1<=7*T+7-floor(T/27). Extremal tight recurrences cannot maintain all required spatial coordinates.',
        ],
        'finite_evidence': [
            'Independent odd center checks replay 955 odd-width and 863 even-width witnesses across 662 bases, with 293 nonstationary two-map patterns and six unbounded symbolic center cases.',
            'The base 1535 checker reconstructs the complete necessary basin, all four exact width 719 entry exclusions, 361 three-layer prefix layers, and the exact zero-center fixed point B4=B3. Eleven literal controls supplement the all-length subset proof.',
            'Independent base 122 checks verify both integer potentials on 36924 recurrent edges and reconstruct 41984 raw endpoints through pair depth 6. The resulting complete tight-run upper bounds are 84 and 26.',
            'Late critical controls retain 126 local suffixes at exponents 3..128, four complete chains in bases 767,1535,3071,49151, and 126 compatible finite centers at exponents 4..129. Three complete literal sources replay all nine maps. Unbounded exponent inequalities and modular arguments are written proofs, not extrapolations of these controls.',
        ],
        'failed_routes_and_limits': [
            'The nonempty base 1535 necessary width 719 basin boundary does not realize eventual S entry. Three horizons alone would not be complete; the fourth exact horizon is also empty.',
            'Complete three-pair homogeneous-branch scouts did not improve the existing base 122 run bounds. Only the extremal tight cyclic cores were refined; no full six-pair expansion of the entire region was needed.',
            'Observed disappearance of length-two odd pulses does not yet prove a universal multi-pulse temporal theorem. The late-critical family instead gives explicit third-depth exceptions.',
            'No arbitrary Q or broad termination theorem, new ordinary Lychrel number, asymptotic frequency limit, sharp density endpoint, or literature novelty claim is made.',
        ],
        'remaining_questions': [
            'Classify deeper avoidance and maximum actual entry delays in the explicit late-critical infinite base family; its three-map finite centers now close uniformly.',
            'Seek actual center returns or stronger global mixing restrictions in the surviving base 122 mixed region; the strict density interval alone does not exclude an infinite orbit.',
            'Understand how the universal interval-center parity rule interacts with repeated entry and stationary growth outside the already excluded classes.',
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


