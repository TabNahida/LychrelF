"""Bind transport and growth proofs after regression and a fresh byte audit."""
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from pathlib import Path

from audit_transport_checkpoint import previous, NEW_ARTIFACTS

ROOT = Path(__file__).resolve().parents[1]
OLD = 'results/auxiliary_checkpoint_verification.json'
OLD_SHA = '659f70e8a32e23fd2cd4cdf484853e726942db2f8413aa9f71354f9c306be8c1'
AUDIT = 'results/transport_repository_audit.json'
TESTS = 'results/transport_checkpoint_test_summary.json'
OUTPUT = 'results/transport_checkpoint_verification.json'
PROOFS = ('docs/auxiliary-head-embeddings.md', 'docs/odd-auxiliary-growth.md',
          'docs/quaternary-auxiliary-defects.md', 'docs/even-auxiliary-growth.md')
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
    validations = {}
    for package, suffix in (('auxiliary_head_embeddings', '_certificate.json.gz'),
                            ('quaternary_auxiliary_defects', '_certificate.json.gz'),
                            ('even_auxiliary_growth', '_certificate.json.gz'),
                            ('odd_auxiliary_growth', '.json.gz')):
        filename = 'results/'+package+suffix
        certificate = read(filename)
        validation = read('results/'+package+'_validation.json')
        assert validation['status'] == package+'_independently_verified'
        assert validation['certificate'] == filename
        assert validation['certificate_sha256'] == digest(filename)
        for data in (certificate, validation):
            assert data['checkpoint'] == OLD and data['checkpoint_sha256'] == OLD_SHA
            assert data['preserved_non_overview_bindings'] == 1169
            assert not data['ordinary_lychrel_existence_asserted']
        validations[package] = without_hashes(validation)
    head = read('results/auxiliary_head_embeddings_certificate.json.gz')
    assert head['all_finite_centers_on_inner_domain'] and head['literal_fixed_head_identity']
    assert head['family_base'] == '2*4^j-6' and head['family_index_minimum'] == 2
    assert head['ternary_all_width_lifetime_upper_bound'] == 8
    assert head['critical_core_conjugacy']['exact_source_domain_equivalence']
    assert head['critical_core_conjugacy']['infinite_finite_seed_persistence_equivalent']
    assert head['critical_core_conjugacy']['inputs'] == 20140
    assert not head['one_fixed_finite_seed_infinite_survival_asserted']
    odd = read('results/odd_auxiliary_growth.json.gz')
    assert len(odd['proved_obstruction_bases']) == 49 and len(odd['unresolved_bases']) == 9
    assert not odd['obstruction_for_all_noncritical_bases_asserted']
    assert not odd['all_odd_Q_orbits_terminate_asserted']
    defect = read('results/quaternary_auxiliary_defects_certificate.json.gz')
    assert defect['infinite_nonpalindromic_Q_finite_seeds_proved']
    assert defect['all_width_growth_language_proved']
    assert not defect['all_infinite_Q_orbits_classified']
    assert not defect['periodic_finite_head_P_obstruction_evaded']
    even = read('results/even_auxiliary_growth_certificate.json.gz')
    for key in ('all_even_root_returns_two_branch_padding_proved',
                'completely_stationary_selected_root_ray_only_base_four',
                'eventually_periodic_pure_repdigit_family_only_base_four',
                'critical_F_padding_has_identical_source_domains'):
        assert even[key]
    for key in ('new_infinite_Q_seed_outside_base_four_proved',
                'arbitrary_Q_orbit_termination_asserted',
                'all_S_growth_cycles_outside_base_four_excluded',
                'cap_survivors_asserted_infinite',
                'second_independent_census_of_nonedges',
                'finite_search_used_as_unbounded_proof'):
        assert not even[key]
    assert even['Q_growth_graphs']['inputs'] == 71240161
    assert even['F_growth_graphs']['inputs'] == 21666835
    engines = read('results/even_auxiliary_engine_crosscheck.json')
    assert engines['status'] == 'even_auxiliary_engines_small_census_verified'
    assert engines['source_files_unchanged_during_check']
    assert (engines['complete_rows'], engines['enumerated_inputs'], engines['growth_edges']) == (39, 43239, 91)
    assert engines['growth_maximum_blocks'] == 3 and engines['lifetime_cap'] == 32
    assert engines['Q_scopes'] == {str(b): [0, 4] for b in (4, 12, 14, 24, 34)}
    assert engines['F_scopes'] == {'6': [0, 3], '122': [0, 3]}
    assert engines['lifetime_scopes'] == {'122': [0, 2], '140': [0, 2]}
    assert not engines['second_complete_large_census'] and not engines['ordinary_lychrel_existence_asserted']
    validations['even_auxiliary_engines_small_census'] = without_hashes(engines)
    return validations


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit['status'] == 'transport_repository_audit_passed'
    assert not audit['errors'] and audit['git_diff_check_passed']
    assert audit['inherited_audit_module_globals_unchanged']
    preservation = audit['previous_auxiliary_manifest']
    assert preservation['manifest'] == OLD and preservation['manifest_sha256'] == OLD_SHA
    assert preservation['bindings_checked'] == 1169
    assert set(audit['new_artifacts_checked']) == {Path(name).name for name in ARTIFACTS}
    assert tests['status'] == 'full_suite_passed'
    assert tests['source_files_unchanged_during_test_run']
    assert tests['tested_implementation_sha256'] == audit['current_implementation_sha256']
    assert tests['auxiliary_sources_sha256'] == audit['auxiliary_sources_sha256']
    assert digest(tests['log']) == tests['log_sha256']
    snapshot = audit['audited_files_sha256']
    excluded_results = {AUDIT, OUTPUT, TESTS, tests['log']}
    assert set(tests['result_input_exclusions']) == excluded_results
    assert tests['result_inputs_unchanged_during_test_run']
    current_result_inputs = {name: value for name, value in snapshot.items()
                             if name.startswith('results/') and name not in excluded_results}
    assert tests['tested_result_inputs_sha256'] == current_result_inputs, 'Result inputs changed since the full regression'
    required = ARTIFACTS+PROOFS+(OLD, TESTS, tests['log'], 'README.md', 'docs/experiments.md')
    assert set(required) <= set(snapshot)
    inventory = {str(path.relative_to(ROOT)) for path in previous.repository_files()
                 if str(path.relative_to(ROOT)) not in (AUDIT, OUTPUT)}
    assert inventory == set(snapshot), ('audited inventory changed',
        sorted(inventory-set(snapshot)), sorted(set(snapshot)-inventory))
    for name, expected in snapshot.items():
        assert digest(name) == expected, ('stale audit', name)
    validations = check_packages()
    proofs = set(old['proof_documents_sha256']) | set(PROOFS)
    artifacts = set(old['artifacts_sha256']) | set(ARTIFACTS) | {
        OLD, 'results/auxiliary_repository_audit.json',
        'results/auxiliary_checkpoint_tests.log',
        'results/auxiliary_checkpoint_test_summary.json'}
    report = {
        'status': 'transport_checkpoint_verified',
        'verified_at_utc': datetime.now(timezone.utc).isoformat(),
        'scope': 'Research progress checkpoint. The continuing Lychrel exploration goal remains active.',
        **{key: audit[key] for key in ('current_implementation_sha256', 'auxiliary_sources_sha256', 'configuration_sha256')},
        'full_test_suite': {key: value for key, value in tests.items() if key not in (
            'status', 'tested_implementation_sha256', 'auxiliary_sources_sha256',
            'tested_result_inputs_sha256', 'source_files_unchanged_during_test_run')},
        'test_summary': TESTS, 'test_summary_sha256': digest(TESTS),
        'tested_implementation_matches_current': True,
        'tested_result_inputs_match_current': True,
        'tested_result_input_count': len(current_result_inputs),
        'audited_input_bytes_rechecked_at_assembly': len(snapshot),
        'audited_inventory_matches_current': True,
        'proof_documents_sha256': {name: digest(name) for name in sorted(proofs)},
        'overview_documents_sha256': {name: digest(name) for name in ('README.md', 'docs/experiments.md')},
        'artifacts_sha256': {name: digest(name) for name in sorted(artifacts)},
        'repository_audit': AUDIT, 'repository_audit_sha256': digest(AUDIT),
        'verification_script': 'scripts/audit_transport_checkpoint.py',
        'verification_script_sha256': digest('scripts/audit_transport_checkpoint.py'),
        'previous_checkpoint': OLD, 'previous_checkpoint_sha256': digest(OLD),
        'previous_checkpoint_preservation': preservation,
        'independent_validation_results': validations,
        'proved_results': [
            'In every base b=2*4^j-6 with j>=2, an explicit fixed literal head with 2j digits on each side satisfies P(H[c])=H[Q(c)] on the full Q source domain. The subfamily j=3 modulo 25 has compatible stationary P and Q rays. This gives no infinite Q seed in those bases.',
            'A separate one-pair ternary head and the frozen nine-map P bound prove that every finite ternary Q orbit completes at most eight maps.',
            'In 49 certified odd bases through 201, a general finite carry criterion proves that an S^k prefix at time t>=2 requires initial width at least 2*len(S)*k. Thus all finite-width growth cycles in that stationary architecture are excluded.',
            'For every positive odd base, a critical second sum on the stationary root cycle occurs exactly when 3 belongs to 5 times the signed powers of two modulo 2b+7. Extending the growth obstruction to every noncritical base remains unproved.',
            'The base-four seeds 010 1^m 031 have explicit infinite nonpalindromic Q orbits. An exact 41-state automaton recognizes every finite radial seed satisfying radial(Q^2(C))=(2)radial(C).',
            'Every stationary root-return Q block in every even base has a complete two-branch center law. Its outer map always exists, while the original padding survives exactly when the inner Q map exists.',
            'Among selected even-base root-cycle rays, eventual agreement of the entire finite radial word at every time is possible only in base four. Eventual periodic pure-repdigit Q families likewise require base four. Finite center defects and longer repeated blocks remain outside these exclusions.',
            'Explicit critical-tail Q heads in bases 6, 122, and 140 transport F_crit. In every base, its single-pair padding has identical source domains, and adding one leading digit b-1 conjugates the raw core to F_crit. Infinite finite-seed persistence for the two maps is equivalent.',
        ],
        'finite_evidence': [
            'The fixed-head checker reconstructs 199 complete stationary carry graphs, 600 literal transport cases, 29524 ternary inputs, 20140 critical/core domain controls, and 20 unrestricted affine column identities.',
            'Odd-base checks reconstruct 32256 layer states and 70260 edges. The exceptional base-five search covers 930021 radial sources through width 12, with maximum 20 successful Q maps. Its complete independent second census stops at width six.',
            'The base-four independent checker reconstructs 287 DFA transitions, 215689 radial sources through width 12, 21845 literal sources through width seven, and 2145 explicit nonpalindromic orbit states.',
            'Even-base growth searches cover 71240161 Q and 21666835 F_crit radial inputs. All recorded edges are independently replayed; no second complete census of nonedges is claimed. No new directed growth cycles occur outside the known base-four controls in the declared scopes.',
            'Previously capped witnesses in bases 122 and 140 fail after exactly 1236 and 1265 successful Q maps. Other cap survivors remain unresolved.',
            'Independent literal arithmetic completely matches 39 small-scope C++ census rows, including all failures, survival counts, ordered edges, and lifetime examples: 43239 inputs and 91 growth edges. This supplements, rather than repeats, the larger searches.',
        ],
        'failed_routes_and_limits': [
            'A literal base-five counterexample disproves extending the base-nineteen backward-persistence premise to every positive odd base. The nine critical bases in the declared range remain unresolved by that theorem.',
            'A base-34 source of width seven has a full four-pair S prefix after two maps. This disproves the proposed even-base extension of the initial-width depth bound.',
            'The new base-four defects do not evade the frozen finite-period fixed-head P embedding obstruction. Q is a different operation from ordinary reverse-and-add.',
            'No stationary direct P-to-Q head reaches a stationary root-return Q cycle. Critical-tail escapes and nonstationary center structures must remain separate cases.',
            'The critical-tail F_crit persistence problem is equivalent to raw-core persistence; the reduction alone is not a simpler independent route to infinity.',
            'No new ordinary Lychrel number, universal Q termination theorem, or classification of every infinite Q orbit is claimed.',
        ],
        'remaining_questions': [
            'Investigate exact growth and critical carries in the nine unresolved odd bases, starting with base five.',
            'Find an actual infinite finite Q center in a base compatible with the new fixed-head embedding, or prove an obstruction for that narrower architecture.',
            'Determine which other base-four Q orbits enter the exact two-map growth language and whether different growth mechanisms admit an outer embedding.',
            'Use both even-base padding branches to track persistent finite defects, while retaining the raw-core equivalence for critical-tail constructions.',
            'Keep a fixed finite source, all map domains, and ordinary palindrome avoidance explicit in any final Lychrel construction.',
        ],
        'git_diff_check_passed': audit['git_diff_check_passed'],
        'errors': audit['errors'],
        'count_scope': 'Assembly rejects stale input bytes or inventories; the final independent verifier rehashes every manifest binding.',
    }
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'manifest': OUTPUT, 'tests': tests['tests_passed'],
                      'python_sources': len(audit['current_implementation_sha256']),
                      'proof_documents': len(proofs), 'artifacts': len(artifacts)}))


if __name__ == '__main__':
    main()
