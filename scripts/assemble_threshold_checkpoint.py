"""Bind all-width growth, an actual fourth entry, and normalized carry structure."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path

from audit_threshold_checkpoint import previous, NEW_ARTIFACTS, NEW_BINARY_ARTIFACTS, PACKAGES

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/periodic_checkpoint_verification.json'
OLD_SHA = 'd0b5b6106baafa716a9a7840fa93463c2beb4ae2879e1a311f6d18bdb4b8a68f'
AUDIT = 'results/threshold_repository_audit.json'
TESTS = 'results/threshold_checkpoint_test_summary.json'
OUTPUT = 'results/threshold_checkpoint_verification.json'
PROOFS = ('docs/odd-single-critical-growth.md', 'docs/odd-higher-valuation-entries.md',
          'docs/base122-carry-normal-form.md', 'docs/odd-two-critical-reset-observations.md',
          'docs/carry-structures-research-paper.md')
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


def require_fields(data, expected):
    for key, value in expected.items():
        assert key in data and type(data[key]) is type(value) and data[key] == value, key


# These are the exact scopes checked in both certificate and independent report.
SCOPE_FIELDS = {'odd_single_critical_growth': {'schema': 'odd-single-critical-growth-v1',
                                'base_scope': 'stationary-positive odd b>=51 with q=1 and v2(b+5)=2',
                                'all_initial_widths': True,
                                'minimum_initial_width_for_any_S_occurrence': '2*L',
                                'minimum_width_attained_at_time_zero': True,
                                'conditional_first_entry_bound': 3,
                                'first_entry_bound_width_scope': 'n>=2*L',
                                'S_departure_followed_by_return_excluded': True,
                                'complete_four_edge_chain_forces_last_predecessor_S': True,
                                'depth_theorem': 'S-depth d>=1 implies n>=2*L+(2*L-3)*(d-1)',
                                'depth_bound': 'max(0,1+floor((n-2*L)/(2*L-3)))',
                                'mixed_positive_S_block_growth_cycles_excluded': True,
                                'sharp_entry_bound_in_infinite_dyadic_subfamily': True,
                                'sharp_entry_subfamily_exponents': 'k=360*j+9, j>=0',
                                'time_three_at_width_2L_in_every_base_asserted': False,
                                'depth_bound_claimed_sharp': False,
                                'all_trajectories_enter_S_asserted': False,
                                'two_critical_sites_asserted': False,
                                'other_valuations_asserted': False,
                                'arbitrary_Q_termination_asserted': False,
                                'ordinary_lychrel_existence_asserted': False,
                                'unbounded_implication_is_written_proof': True},
 'odd_higher_valuation_entries': {'schema': 'odd-higher-valuation-entries-v1',
                                  'base': 3507,
                                  'pair_count': 696,
                                  'critical_count': 1,
                                  'valuation_b_plus_5': 3,
                                  'critical_phase': 681,
                                  'initial_width_scope': 'n>=1392',
                                  'entry_time_bound_conditional_on_entry': 4,
                                  'sharp_for_this_base': True,
                                  'witness_initial_width': 1393,
                                  'witness_first_entry_time': 4,
                                  'fifth_avoiding_prefix_language_empty': True,
                                  'fourth_avoiding_prefix_language_nonempty': True,
                                  'all_trajectories_enter_S_asserted': False,
                                  'uniform_nu_three_bound_asserted': False,
                                  'short_width_entry_bound_asserted': False,
                                  'global_minimum_witness_width_asserted': False,
                                  'arbitrary_Q_termination_asserted': False,
                                  'ordinary_lychrel_existence_asserted': False},
 'base122_carry_normal_form': {'schema': 'base122-carry-normal-form-v1',
                               'base': 122,
                               'exceptional_source_alphabet': [60, 121, 182],
                               'normalized_pending_digit': 'r=k+e-f',
                               'normalized_output_identity': 'y=242-r-r_next+123*(E-f)',
                               'exterior_root_codes': [147, 171],
                               'exterior_recurrence': 'z_next=113-2*z+121*f-D',
                               'exterior_next_normalized_pending': 'r_next=112-z_next',
                               'exterior_cycle_applies_to_every_positive_temporal_period': True,
                               'exterior_cycle_requires_all_phases_in_broad_domain': True,
                               'finite_center_acceptance_inferred': False,
                               'arbitrary_period_spatial_extension_asserted': False,
                               'all_period_periodic_limits_excluded': False,
                               'all_width_termination_asserted': False,
                               'ordinary_lychrel_existence_asserted': False,
                               'additive_conservation_variable_count': 2195,
                               'additive_conservation_rank': 2193,
                               'additive_conservation_scope': 'V(q_next)+W(y)=V(q)+W(x) on every legal '
                                                              'raw column',
                               'nonconstant_real_additive_conservation_laws_excluded': True,
                               'monotone_potential_scope': 'V(q_next)+W(y)<=V(q)+W(x) on every legal '
                                                           'raw column',
                               'context_dependent_potentials_excluded': False,
                               'naive_pending_transfer': '-2*(2*I+T)^(-1)',
                               'naive_transfer_minimum_spectral_magnitude': [2, 3],
                               'naive_transfer_maximum_spectral_magnitude': [2, 1],
                               'naive_uniform_contraction_asserted': False}}
REPORT_FIELDS = {'odd_single_critical_growth': {'whole_root_control_bases': 11,
                                'exact_short_width_horizons': 44,
                                'finite_pullbacks': 110,
                                'certificate_nodes': 40459,
                                'all_exact_short_width_sources_empty': True,
                                'imports_new_producer_arithmetic': False,
                                'unbounded_implication_verified_by_finite_census': False},
 'odd_higher_valuation_entries': {'empty_products': 3,
                                  'complete_product_layers_compared': 2065,
                                  'complete_product_columns': 2062,
                                  'literal_maps': 4,
                                  'literal_digit_stages': 5,
                                  'literal_source_width': 1393,
                                  'witness_raw_prefix_columns': 2784,
                                  'center_addition_columns': 20,
                                  'literal_addition_columns': 11156,
                                  'all_saved_reachable_layers_compared': True,
                                  'imports_new_producer_arithmetic': False,
                                  'exploratory_census_used_as_proof': False},
 'base122_carry_normal_form': {'raw_carry_states': 1952,
                               'complete_raw_columns': 474336,
                               'exceptional_columns': 1952,
                               'exception_counts': [[60, False, True, 488],
                                                    [121, True, False, 488],
                                                    [121, True, True, 488],
                                                    [182, False, True, 488]],
                               'exterior_raw_columns': 486,
                               'exterior_domain_compatible_columns': 450,
                               'exterior_cyclic_symbols': 105,
                               'exterior_cyclic_labelled_arcs': 400,
                               'additive_conservation_variable_count': 2195,
                               'additive_conservation_rank': 2193,
                               'additive_conservation_real_nullity': 2,
                               'monotone_equality_class_counts': [[1924, 124],
                                                                  [565, 112],
                                                                  [477, 2],
                                                                  [21, 2],
                                                                  [21, 2]],
                               'monotone_common_row_class_size': 1932,
                               'imports_new_producer_arithmetic': False}}

def check_packages():
    """Require exact supported scope and current independently reconstructed evidence."""
    from importlib import import_module
    assert set(SCOPE_FIELDS) == set(REPORT_FIELDS) == set(PACKAGES)
    validations = {}
    for package in PACKAGES:
        filename = 'results/'+package+'_certificate.json.gz'
        certificate = read(filename)
        validation = read('results/'+package+'_validation.json')
        checker = import_module('validate_'+package)
        assert set(certificate['source_hashes']) == checker.BOUND_FILES
        assert validation['status'] == package+'_independently_verified'
        assert validation['certificate'] == filename
        assert validation['certificate_sha256'] == digest(filename)
        for data in (certificate, validation):
            assert data['checkpoint'] == OLD and data['checkpoint_sha256'] == OLD_SHA
            assert data['preserved_non_overview_bindings'] == 3544
            require_fields(data, SCOPE_FIELDS[package])
            for name, expected in data.get('source_hashes', {}).items():
                assert digest(name) == expected, (package, name)
        require_fields(validation, REPORT_FIELDS[package])
        validations[package] = without_hashes(validation)
    return validations


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'threshold_repository_audit_passed'
    assert not audit['errors'] and audit['git_diff_check_passed']
    assert audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_periodic_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 3544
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
        OLD, 'results/periodic_repository_audit.json',
        'results/periodic_checkpoint_tests.log', 'results/periodic_checkpoint_test_summary.json'}
    report = {
        'status': 'threshold_checkpoint_verified',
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
        'verification_script': 'scripts/audit_threshold_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_threshold_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validations,
        'proved_results': [
            'For stationary-positive odd b>=51 with q=1 and v2(b+5)=2, every source width n and every defined iterate of S-depth d>=1 satisfy n>=2L+(2L-3)*(d-1). Sources below 2L never acquire S, and compatible positive S-block growth cycles are excluded.',
            'Base 3507 has an actual source of width 1393 whose first S entry is at time four. Complete predecessor products prove that four is the conditional maximum for source widths at least 1392 in this particular base.',
            'In base 122, exact normalized carry identities and the arbitrary-period outer-interface constraints give a finite temporal graph without selecting a period. This does not classify all spatial extensions.',
        ],
        'finite_evidence': [
            'Eleven eligible odd bases supply 44 complete short-boundary horizons, 110 exact finite pullbacks and 40459 saved DAG nodes, independently reconstructed.',
            'The base 3507 witness is checked by actual digit arithmetic, and all layers of the three empty complete predecessor products are independently compared.',
            'The base 122 normalization checks every raw carry column and retains all carry-labelled temporal arcs.',
        ],
        'failed_routes_and_limits': [
            'A three-step theorem alone leaves a fourth horizon from width 2L-1. Reflection, the stronger four-edge conclusion and terminal parity close that gap in the stated q=1, valuation-two class.',
            'Higher-valuation local windows do not uniformly become empty at the base 3507 cutoff. The wider census and q2 enlarged reset remain exploratory and are not universal proofs.',
            'Naive base 122 spectral contraction fails because the unconstrained multiplier can reach magnitude two. The normalized outer graph alone does not prove an all-period spatial obstruction or arbitrary Q termination.',
            'No ordinary reverse-and-add Lychrel number or literature priority is asserted.',
        ],
        'remaining_questions': [
            'Prove reset control for two critical sites and determine sharp entry and depth bounds at higher valuations.',
            'Extend the base 122 normalized temporal constraints through arbitrary spatial depth and control aperiodic exteriors.',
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


