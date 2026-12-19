"""Bind the reviewed arithmetic-support and finite-fatal-word continuation.

Verify frozen evidence, report scope, review hashes, and exact inventory.
Do not rerun producer scans, historical tests, or raw pulse replays.
"""
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
import argparse
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.check_scalar_pulse_checkpoint import check_text, digest, inventory
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/conductor_pulse_checkpoint_verification.json'
BASELINE_SHA = '69ebc8ef9fbbc81bdea6cc2e8d95a8b7d7d2835eb2a73ff9a286c8b88e5c3bc6'
MANIFEST = 'results/short_orbit_pulse_checkpoint_verification.json'
PAPER = 'docs/odd-pulse-short-orbit-research-continuation.md'
AUDIT = 'docs/odd-pulse-short-orbit-integration-audit.md'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
PACKAGES = (
    ('docs/odd-pulse-fixed-support-extinction.md',
     'scripts/validate_odd_pulse_fixed_support.py',
     'results/odd_pulse_fixed_support.json',
     'docs/odd-pulse-fixed-support-extinction-review.md'),
    ('docs/odd-pulse-local-phase-arithmetic.md',
     'scripts/validate_odd_pulse_local_phase_arithmetic.py',
     'results/odd_pulse_local_phase_arithmetic.json',
     'docs/odd-pulse-local-phase-arithmetic-review.md'),
    ('docs/odd-pulse-short-memory-fatal-words.md',
     'scripts/validate_odd_pulse_short_memory_fatal_words.py',
     'results/odd_pulse_short_memory_fatal_words.json',
     'docs/odd-pulse-short-memory-fatal-words-review.md'),
    ('docs/odd-pulse-short-orbit-paired-avoidance.md',
     'scripts/odd-pulse-short-orbit-paired-controls.py',
     'results/odd-pulse-short-orbit-paired-controls.json',
     'docs/odd-pulse-short-orbit-paired-avoidance-review.md'),
)
SCOPE = {
    'goal': 'Continue odd-base proof research; the research goal remains active.',
    'qualifying_class': 'Stationary-positive, two-critical, valuation-two odd-base references; N=2b+7, L=ord_N(-2).',
    'weighted_criterion': 'N>=2^44 and N>=16W(N)^4, W(N)=product p^min(e_p,w_p), w_p=v_p(2^(p-1)-1).',
    'fixed_support': 'Every qualifying modulus on fixed finite support S is extinct above max(2^44,16C_S^4), C_S=product p^w_p.',
    'varying_support': 'Every e_p>=5w_p at N>=2^44, or every e_p>=3w_p at N>=2^72, suffices.',
    'local_phase': 'All primes must select one common logarithm phase modulo four; odd roots require one common sign.',
    'new_complete_family': 'N=8389^k for all positive k=1 modulo four; k>=5 analytic, k=1 from a frozen complete certificate.',
    'clearance': 'Finite limiting fatal words transfer with explicit memory and geometric reference-error margins.',
    'four_column': '(7m+S-6)/16<=r<=(23m-S-12)/32 at even A/C starts, m>=9S+24, actual seed residue; D/B by complement.',
    'time_budget': 'S=F(P-8)<5L/3; a usable visit to F4 is a certificate, with N>=60L+105 a sufficient size condition.',
    'paired_family': 'Two distinct cosets avoid old fixed-budget F in an infinite nonqualifying family; actual critical-coordinate coset hits F and the paired family hits new F4.',
    'composition': 'Global extinction by J-1 implies the inherited third reset and fourth avoiding-chain exclusion in the same necessary L-pair relation.',
    'unproved': 'Uniform short odd-root encounter or extinction, remaining small cases, all-width entry, unrestricted auxiliary termination, and ordinary Lychrel existence.',
}


def inherited():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2140
    old = set(baseline['inherited_non_overview_files_sha256']) | set(baseline['new_files_sha256'])
    assert len(old) == 2125
    old |= OVERVIEWS | {BASELINE}
    assert old <= inventory()
    return old


def flags(data, true=(), false=()):
    for key in true:
        assert data[key] is True, key
    for key in false:
        assert data[key] is False, key


def check_reports():
    reports, source_count = [], 0
    for note, script, name, review in PACKAGES:
        data = json.loads((ROOT/name).read_text())
        assert data['baseline_sha256'] == BASELINE_SHA
        assert {note, script} <= set(data['source_sha256'])
        for source, expected_hash in data['source_sha256'].items():
            assert digest(source) == expected_hash, (name, source)
            source_count += 1
        assert (ROOT/review).exists()
        reports.append(data)
    support, phase, words, paired = reports

    assert support['status'] == 'fixed_support_and_weighted_power_extinction_controls_passed'
    assert support['summary'] == {
        'small_prime_certificates': 10, 'delayed_lifting_primes': 2,
        'prime_power_order_controls': 42, 'mixed_support_order_controls': 8,
        'false_radical_bound_controls': 1}
    constants = support['exact_constants']
    assert constants['weighted_criterion'] == 'N>=2^44 and N>=16W(N)^4'
    assert Fraction(constants['weighted_length_margin_at_2_to_44']) == 8232020634
    assert constants['fifth_weighted_exponent_cutoff'] == 44
    assert constants['cubic_weighted_exponent_cutoff'] == 72
    assert Fraction(constants['cubic_length_threshold_coefficient']) == Fraction(1285, 1536)
    assert Fraction(constants['cubic_length_margin_at_2_to_72']) > 0
    flags(support, true=(
        'unbounded_fixed_support_finiteness_proved_in_note',
        'unbounded_weighted_power_classes_proved_in_note',
        'all_earlier_boundary_histories_allowed',
        'third_reset_and_fourth_avoiding_exclusion_under_hypotheses'), false=(
        'all_powers_of_a_qualifying_seed_assumed_qualifying',
        'non_wieferich_assumption_used_in_general_order_bound',
        'remaining_fixed_support_moduli_exhaustively_checked',
        'all_odd_root_extinction_asserted', 'finite_controls_used_as_unbounded_proof',
        'floating_point_arithmetic_used', 'broad_base_scan_performed',
        'raw_pulse_replay_performed', 'historical_test_suites_rerun',
        'ordinary_lychrel_existence_asserted'))

    assert phase['status'] == 'local_phase_arithmetic_and_8389_family_exact_checks_passed'
    table = phase['parity_modulus_classes']
    assert len(table) == 8
    assert [r['N_mod_240'] for r in table if r['jacobi_15'] == 1] == [53, 181, 197, 229]
    assert [r['N_mod_240'] for r in table if r['jacobi_15'] == -1] == [37, 101, 133, 149]
    family = phase['opposite_sign_family']
    assert family['modulus'] == '8389^k'
    assert family['exponents'] == 'all positive k=1 modulo 4'
    assert family['common_signature'] == -1
    flags(family, true=('extinction_for_all_qualifying_exponents',
                        'third_normalized_reset_proved', 'fourth_avoiding_prefix_chain_excluded'))
    bridge = phase['archived_base_case']
    assert bridge['relative_extinction_phase'] == 14
    assert bridge['relative_target_boundary'] == 1396
    assert bridge['archived_tail_layer_sizes'][-1] == 0
    flags(bridge, true=('complete_incoming_seed_superset',), false=('new_raw_replay_performed',))
    for key in ('certificate', 'validation'):
        assert digest(bridge[key]) == bridge[key+'_sha256']
    flags(phase, false=(
        'new_general_short_odd_orbit_extinction_asserted',
        'phase_sign_is_an_odd_root_obstruction_asserted',
        'local_signatures_suffice_for_full_membership_asserted',
        'new_power_scale_order_lower_bound_asserted',
        'earlier_local_root_window_unreachability_asserted',
        'broad_prime_or_base_scan_performed', 'large_reference_orbit_enumerated',
        'new_raw_tail_replay_performed', 'inherited_test_suites_rerun',
        'ordinary_lychrel_existence_asserted', 'unrestricted_auxiliary_termination_asserted'))

    assert words['status'] == 'short_memory_clearance_and_four_column_extension_verified'
    assert words['four_column_extension']['summary'] == {
        'parameter_cases': 3168, 'complete_raw_sources': 101376,
        'raw_edges': 284268, 'ordinary_boundary_rows': 700,
        'exceptional_boundary_rows': 0, 'cases_surviving_three_columns': 2578}
    cylinders = words['limiting_fatal_word_controls']
    assert cylinders['depth'] == 4 and len(cylinders['cylinders']) == 64
    assert cylinders['fatal_cylinder_count'] == sum(r['fatal'] for r in cylinders['cylinders']) == 24
    assert len(cylinders['merged_open_regions']) == 8
    assert cylinders['internal_dyadic_endpoints_require_clearance'] is True
    assert words['clearance_transfer_controls']['summary']['parameter_cases'] == 256
    assert len(words['clearance_transfer_controls']['windows']) == 16
    flags(words['size_and_obstruction_controls'],
          true=('modulus_17_limiting_obstruction_caught',),
          false=('all_qualifying_short_orbits_forced_to_hit_asserted',))
    witness = words['invalid_seed_residue_witness']
    assert witness['normalized_values'] == [518, 506, 105, -1, 233]
    assert len(witness['raw_edges']) == 4 and witness['seed_reachability_asserted'] is False
    flags(words, true=(
        'all_prior_boundary_histories_allowed', 'new_general_clearance_lemma_proved',
        'memory_budget_proportional_to_elapsed_phase', 'new_bounded_raw_controls_performed'),
        false=('uniform_short_orbit_extinction_asserted',
               'ordinary_lychrel_existence_asserted', 'historical_suites_or_scans_rerun',
               'independent_review_of_new_results_recorded'))

    assert paired['status'] == 'paired_avoidance_graph_and_family_controls_passed'
    graph = paired['paired_open_atom_graph']
    assert len(graph['partition_endpoints']) == 167
    assert len(graph['retained_open_atoms']) == 102
    assert sum(len(v) for v in graph['edges'].values()) == 244
    assert sorted(map(len, graph['cyclic_components'])) == [2, 2, 70]
    assert len(graph['main_component_odd_paths_to_complement']) == 70
    assert graph['endpoint_orbits_classified'] is False
    rows = paired['selected_family_controls']
    assert [r['h'] for r in rows] == [25, 75, 175]
    assert sum(r['coset_residues_checked'] for r in rows) == 1100
    for row in rows:
        assert row['N'] == (4**row['h']+1)//125
        assert row['P'] == 2*row['h'] and row['L'] == 4*row['h']
        assert row['critical_hit']['relative_even_phase'] == row['P']-8
        assert row['new_four_column_region_hit']['relative_even_phase'] == row['P']-16
        flags(row, true=('positivity_5_absent_from_H', 'root_ratio_absent_from_K', 'initial_77_absent_from_K'))
    assert paired['h_25_same_orbit_gcd_restrictions'] == [1, 1]
    flags(paired, true=('unbounded_pair_avoidance_and_membership_failures_proved_in_note',),
          false=('same_orbit_condition_included_in_relaxation',
                 'qualifying_extinction_counterexample_asserted', 'uniform_odd_root_extinction_proved',
                 'raw_pulse_replay_performed', 'archived_suites_rerun', 'broad_base_scan_performed'))
    assert source_count == 45
    return source_count


def check_reviews():
    count = 0
    pattern = r'\|\s*`?([^|`\n]+?)`?\s*\|\s*`?([0-9a-f]{64})`?\s*\|'
    for note, script, report, review in PACKAGES:
        bindings = re.findall(pattern, (ROOT/review).read_text())
        assert {note, script, report} <= {name.strip() for name, _ in bindings}
        for name, expected_hash in bindings:
            assert digest(name.strip()) == expected_hash, (review, name)
            count += 1
    assert count == 20
    return count


def expected():
    old = inherited()
    sources = check_reports()
    reviews = check_reviews()
    names = inventory()-{MANIFEST}
    additions = names-old
    planned = {name for package in PACKAGES for name in package}
    planned |= {PAPER, AUDIT, 'scripts/check_short_orbit_pulse_checkpoint.py'}
    assert additions == planned, ('unexpected inventory delta', additions ^ planned)
    check_text(additions | OVERVIEWS)
    subprocess.run(['git', 'diff', '--check'], cwd=ROOT, check=True)
    return {
        'status': 'short_orbit_pulse_delta_checkpoint_verified',
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_direct_bindings': 2140,
        'preserved_unique_non_overview_paths': 2125, 'scope': SCOPE,
        'inherited_baseline_tests': 1254, 'inherited_previous_delta_tests': [28, 21, 14, 7],
        'inherited_suites_rerun': False, 'new_unittest_modules': [],
        'source_bound_validation_reports': len(PACKAGES),
        'validation_source_bindings_checked': sources,
        'independent_proof_reviews_complete': True,
        'reviewed_source_bindings_checked': reviews,
        'mathematical_proof_assistant_certificate_asserted': False,
        'historical_raw_replays_rerun_at_integration': False,
        'proof_reviews_sha256': {p[3]: digest(p[3]) for p in PACKAGES},
        'validation_reports_sha256': {p[2]: digest(p[2]) for p in PACKAGES},
        'paper': PAPER, 'paper_sha256': digest(PAPER),
        'integration_audit': AUDIT, 'integration_audit_sha256': digest(AUDIT),
        'inventory_size_excluding_this_manifest': len(names), 'new_files': sorted(additions),
        'inherited_non_overview_files_sha256': {name: digest(name) for name in sorted(old-OVERVIEWS)},
        'new_files_sha256': {name: digest(name) for name in sorted(additions)},
        'overview_documents_sha256': {name: digest(name) for name in sorted(OVERVIEWS)},
        'english_text_and_local_links_checked': True, 'git_diff_check_passed': True,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    data = expected()
    if args.write:
        data['verified_at_utc'] = datetime.now(timezone.utc).isoformat()
        (ROOT/MANIFEST).write_text(json.dumps(data, indent=2)+'\n')
    else:
        saved = json.loads((ROOT/MANIFEST).read_text())
        datetime.fromisoformat(saved.pop('verified_at_utc'))
        assert saved == data, 'checkpoint differs in sources, scope, or inventory'
    print(json.dumps({'status': data['status'], 'manifest': MANIFEST,
                      'manifest_sha256': digest(MANIFEST),
                      'new_files': len(data['new_files']),
                      'validation_reports': len(PACKAGES),
                      'preserved_bindings': 2140}))


if __name__ == '__main__':
    main()
