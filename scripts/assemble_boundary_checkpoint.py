"""Bind full center boundaries, higher periods, and deeper transfer invariants."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path

from audit_boundary_checkpoint import previous, NEW_ARTIFACTS, SCOUT_ARTIFACTS, PACKAGES

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/interface_checkpoint_verification.json'
OLD_SHA = '1562310819206ba3f5e84a857aaf4f34bb99bd932b2ac24d7fc1b216abcd04bc'
AUDIT = 'results/boundary_repository_audit.json'
TESTS = 'results/boundary_checkpoint_test_summary.json'
OUTPUT = 'results/boundary_checkpoint_verification.json'
PROOFS = ('docs/compatible-center-returns.md', 'docs/compatible-higher-periods.md',
          'docs/base26-recurrent-centers.md', 'docs/odd-depth-transfer-invariants.md',
          'docs/base122-center-return-residues.md')
ARTIFACTS = tuple('results/'+name for name in NEW_ARTIFACTS+SCOUT_ARTIFACTS)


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
        if validation.get('passed') is True:
            assert validation['passed'] is True
        else:
            assert validation['status'] == package+'_independently_verified'
            assert validation['certificate'] == filename
        assert validation['certificate_sha256'] == digest(filename)
        for data in (certificate, validation):
            assert data['checkpoint'] == OLD and data['checkpoint_sha256'] == OLD_SHA
            assert data['preserved_non_overview_bindings'] == 1389
        assert certificate['ordinary_lychrel_existence_asserted'] is False
        validations[package] = without_hashes(validation)
    centers = read('results/compatible_center_returns_certificate.json.gz')
    assert centers['both_second_overflow_branches_retained']
    assert centers['all_width_conditional_head_and_padding_laws']
    assert centers['one_block_embeds_broad_orbits_and_returns_into_narrow']
    assert centers['unrestricted_width_broad_narrow_infinite_existence_equivalent']
    assert not centers['solver_unsat_used_as_proof']
    assert validations['compatible_center_returns']['complete_radial_sources'] == 8010
    assert validations['compatible_center_returns']['literal_transport_checks'] == 16020
    higher = read('results/compatible_higher_periods_certificate.json.gz')
    assert higher['primitive_period_four_necessary_rays_exist']
    assert not higher['finite_center_realization_of_necessary_rays_asserted']
    assert not higher['all_temporal_periods_classified']
    assert higher['analysis']['four_map_forcing_radius'] == 67
    assert higher['noncritical_period_four_necessary_rays_are_four_rotations']
    assert higher['period_four_limit_forces_raw_core_or_new_center_persistence']
    assert higher['broad_center_head_construction_all_widths']
    assert higher['broad_to_narrow_padding_all_widths']
    assert higher['broad_narrow_infinite_seed_existence_equivalent']
    assert validations['compatible_higher_periods']['full_graph_reconstructed']
    assert validations['compatible_higher_periods']['noncritical_rays_exhausted'] == 4
    recurrent = read('results/base26_recurrent_centers_certificate.json.gz')
    assert recurrent['narrow_all_width_stable_exterior_necessity']
    assert recurrent['narrow_all_positive_block_return_stripping_equivalence']
    assert not recurrent['broad_exterior_rigidity_asserted']
    assert not recurrent['finite_center_infinite_orbit_asserted']
    assert validations['base26_recurrent_centers']['literal_stripping_controls'] == 2808
    assert validations['base26_recurrent_centers']['small_boundary_sources'] == 54
    odd = read('results/odd_depth_transfer_invariants_certificate.json.gz')
    assert odd['all_fixed_inverse_depths_theorem'] and odd['base_unbounded_coordinate_bounds']
    assert odd['first_carry_rigidity_class'] == 'b=1 mod 4, b>5'
    assert not odd['uniform_bound_on_inverse_depth_asserted']
    assert not odd['finite_center_realizability_asserted']
    assert validations['odd_depth_transfer_invariants']['unbounded_even_half_bad_carry_systems'] == 320
    assert validations['odd_depth_transfer_invariants']['naive_lift_counterexamples_verified'] == 2
    assert validations['odd_depth_transfer_invariants']['complete_annotated_graphs'] == 650
    assert validations['odd_depth_transfer_invariants']['control_bases'] == 322
    assert validations['odd_depth_transfer_invariants']['full_symbolic_lift_identities'] == 1024
    assert validations['odd_depth_transfer_invariants']['carry_coefficient_cases'] == 512
    return validations


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'boundary_repository_audit_passed'
    assert not audit['errors'] and audit['git_diff_check_passed']
    assert audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_interface_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 1389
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
        OLD, 'results/interface_repository_audit.json',
        'results/interface_checkpoint_tests.log', 'results/interface_checkpoint_test_summary.json'}
    report = {
        'status': 'boundary_checkpoint_verified',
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
        'verification_script': 'scripts/audit_boundary_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_boundary_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validations,
        'proved_results': [
            'The two base26 terminal carries have a common full-domain center formula. Exact conditional head and padding identities hold at every width; any cycle of actual positive-block center returns suffices for an infinite auxiliary orbit.',
            'Adding one eleven-pair block embeds every broad base26 orbit and every positive-block return into the narrow system. Infinite finite-seed existence is equivalent for broad, narrow and stripped A/B systems at unrestricted width.',
            'Every base26 center-return edge satisfies explicit modulo25 transport. Mixed-block cycles with total block count not divisible by five force phase-dependent center residues. Odd-width return targets also satisfy modulo27 restrictions.',
            'The complete base122 period-four necessary graph has primitive period-four rays. A successful four-map endpoint return of the first67 pairs forces one of three17-pair temporal head alternatives, without a center-width cap.',
            'The noncritical period-four necessary limits are exactly four temporal rotations of one finite-head/periodic-tail ray. Complementation reduces their alternating center problem to a single partial map with stationary padding.',
            'Retaining both base122 terminal branches gives a broader autonomous center map. One eight-pair block embeds every broad orbit into a narrow orbit, making infinite finite-seed existence equivalent at unrestricted width.',
            'Base122 center-return cycles obey an exact modulo121 transport law. Total block counts outside five force residue95 modulo121; counts divisible by five but not55 force residue7 modulo11. Every odd-width return target is112 modulo123.',
            'For the selected narrow base26 center maps, sufficiently long segments force the stable exterior16/20; exact conditional stripping reduces all positive-block growth returns. Broad-domain exterior rigidity fails.',
            'Two integer heights and a dyadic quotient parity give a correct invariant at every fixed odd inverse depth. The per-phase NFA state bound is polynomial in root-word length, independent of base magnitude; b=1 mod4 above5 has stronger first-carry rigidity and a lower degree.',
        ],
        'finite_evidence': [
            'The full-boundary validator independently checks8010 radial sources through width4,16020 literal transport identities, and every selected head/padding carry path. No bounded return or cap survivor occurs.',
            'The broad-center SMT probe saves exact widths, periods, query digests and timeouts. No SAT model was found; UNSAT responses are not independent certificates.',
            'Separate producer-only base122 narrow and broad censuses each cover7293039 radial sources through width5. All fail by19 and263 successful maps respectively, with no selected padding-prefix return candidate. These censuses are not theorem premises.',
            'The base122 residue proof is accompanied by13310 affine-iteration cases covering every residue modulo121 and two full block-count periods; its all-width conclusion follows from the written algebra.',
            'Package-specific validation summaries below distinguish complete graphs, actual finite trajectories, and necessary paths without finite centers.',
        ],
        'failed_routes_and_limits': [
            'Fixing the inner second overflow to one omits a valid center branch. Its narrow rigidity theorem does not transfer to the union of both branches.',
            'Omitting the lower quotient parity breaks deeper odd congruences; explicit base5 and base51 accepted-prefix witnesses refute that simplification. Fixed-depth polynomial bounds do not bound temporal inverse depth or prove termination.',
            'The base122 period-two and period-three stationary necessary-ray result does not extend to period four. Primitive-period-four carry rays do not themselves supply a finite seed.',
            'No ordinary Lychrel existence or nonexistence theorem, universal auxiliary termination theorem, or novelty claim is made.',
        ],
        'remaining_questions': [
            'Realize a nonstationary compatible necessary ray with an actual finite center or prove a structural obstruction.',
            'Use the proven fixed-depth odd inverse invariants to seek a uniform temporal-depth bound without assuming the unproved seven-height set.',
            'Exploit the full center domains and mixed-block return graph, keeping temporal carry correlations and exact finite-center closure.',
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


