"""Preserve the root-window baseline and bind character and sparse-carry proofs.

Verify source-bound reports rather than rerunning unchanged suites or raw
scans. Mathematical reviews and finite controls retain separate scopes.
"""
from datetime import datetime, timezone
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

BASELINE = 'results/root_window_checkpoint_verification.json'
BASELINE_SHA = '9c498b82c2fe2c9840716b75820343c7bc33fe669e498ea101708c5fdbd1d80e'
MANIFEST = 'results/character_pulse_checkpoint_verification.json'
PAPER = 'docs/odd-pulse-character-research-continuation.md'
AUDIT = 'docs/odd-pulse-character-integration-audit.md'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
REPORTS = (
    'results/odd_even_root_arithmetic_extension.json',
    'results/odd_root_centered_compatibility.json',
    'results/odd_pulse_boundary_contact_constraints_validation.json',
    'results/odd_pulse_character_bound.json',
    'results/odd_pulse_long_orbit_extinction.json',
)
REVIEWS = (
    'docs/odd-even-root-arithmetic-extension-review.md',
    'docs/odd-root-exact-memory-review.md',
    'docs/odd-pulse-boundary-contact-review.md',
    'docs/odd-pulse-character-bound-review.md',
    'docs/odd-pulse-long-orbit-review.md',
    'docs/odd-pulse-long-orbit-secondary-review.md',
)
SCOPE = {
    'goal': 'Continue odd-base proof research; the research goal remains active.',
    'even_root': 'Every qualifying even-root instance N>=2^96 has uniform first-pulse extinction by J-1.',
    'long_orbit': 'Every qualifying N>=2^128 with L>=N/16 has uniform first-pulse extinction by J-1, for either signed-root phase parity.',
    'odd_family': 'N=6661^k, positive k>=13 and k=1 modulo four, is covered by the long-orbit theorem.',
    'arithmetic_families': 'Independent exponents N=13^a*29^c*137^d with a,c>=0, a+c>=1, d>=1, a+c+2d=3 modulo four; and N=12037^k with k=1 modulo four.',
    'composition': 'The stated extinction classes inherit third normalized reset and fourth avoiding-chain exclusion in the same complete necessary L-pair inverse-prefix relation.',
    'formal_memory': 'Uniform bound 16N^(3/4)(1+ln N)(2+ln N)+3, proved analytically including imprimitive characters.',
    'exceptional_count': 'O(n/log n) uniformly over nonrepeating reference arcs; O(n^(2/3)log(n+2)^(1/3)) uniformly on 6661 prime powers.',
    'odd_local': 'Every finite radius has infinitely many qualifying 6661-power local raw windows with s=s^0 and Z=0 throughout; their seed-to-window reachability remains separate from the proved failure of seed survival through J in sufficiently large members.',
    'evidence': 'Exact constants and finite arithmetic/raw/Fourier controls are distinct from analytic unbounded proofs; floating tolerances are not used to prove infinite inequalities.',
    'unproved': 'Uniform coverage of remaining smaller moduli and sufficiently short odd-root orbits, unrestricted all-width entry bounds, arbitrary auxiliary termination, and ordinary Lychrel existence.',
}


def inherited():
    assert digest(BASELINE) == BASELINE_SHA
    data = json.loads((ROOT/BASELINE).read_text())
    assert preserve(data) == 2083
    old = set(data['inherited_non_overview_files_sha256']) | set(data['new_files_sha256'])
    assert len(old) == 2072
    old |= OVERVIEWS | {BASELINE}
    assert old <= inventory()
    return old


def check_reports():
    payloads = []
    source_count = 0
    for name in REPORTS:
        data = json.loads((ROOT/name).read_text())
        assert data['source_sha256'], name
        for source, expected_hash in data['source_sha256'].items():
            assert digest(source) == expected_hash, (name, source)
            source_count += 1
        payloads.append(data)
    arithmetic, centered, boundary, character, long_orbit = payloads
    assert arithmetic['status'] == 'unbounded_arithmetic_extensions_certified'
    assert arithmetic['summary'] == {
        'small_prime_certificates': 4, 'product_order_cases': 3,
        'independent_product_controls': 11, 'prime_power_controls': 5,
        'all_selected_controls_pass': True}
    for flag in ('uniform_extinction_for_stated_families_proved',
                 'third_normalized_reset_for_stated_families_proved',
                 'fourth_avoiding_prefix_chain_excluded_for_stated_families',
                 'arbitrary_prior_boundary_histories_allowed'):
        assert arithmetic[flag] is True, flag
    for flag in ('all_qualifying_even_root_bases_settled',
                 'all_exponent_result_is_finite_extrapolation',
                 'large_root_words_enumerated', 'broad_base_scan_performed',
                 'new_raw_tail_replay_performed', 'inherited_test_suites_rerun',
                 'unrestricted_auxiliary_termination_proved', 'ordinary_lychrel_existence_proved'):
        assert arithmetic[flag] is False, flag
    assert centered['status'] == 'bounded_odd_root_centered_compatibility_controls_passed'
    assert centered['raw_selected_paths_checked'] == 3
    assert centered['raw_columns_checked'] == 12
    for flag in ('actual_seed_reachability_proved', 'full_root_or_tail_scan_performed',
                 'uniform_extinction_disproved', 'ordinary_lychrel_existence_asserted'):
        assert centered[flag] is False, flag
    assert boundary['status'] == 'boundary_classification_and_sublinear_gap_bound_verified'
    assert boundary['summary'] == {
        'raw_boundary_edges': 192, 'reference_columns': 1040,
        'extreme_reference_columns': 24, 'raw_edges': 171798,
        'short_gap_certificates': 696, 'ordinary_boundary_intermediate_states': 2398,
        'direct_prime_power_mass_checks': 24}
    assert boundary['ordinary_boundaries_allowed_between_exceptional_visits'] is True
    for flag in ('scalar_post_boundary_existence_assumed',
                 'uniform_odd_base_extinction_asserted', 'ordinary_lychrel_existence_asserted'):
        assert boundary[flag] is False, flag
    assert character['status'] == 'analytic_memory_constants_and_bounded_fourier_controls_passed'
    assert character['summary'] == {'primitive_characters': 46, 'imprimitive_characters': 4,
                                     'subgroup_twisted_sums': 84, 'interval_lengths': 43}
    assert character['exact_constants']['threshold_power_of_two'] == 96
    assert character['mathematical_proof_written'] is True
    assert character['independent_mathematical_review_complete'] is True
    for flag in ('numerical_checks_used_as_unbounded_proof',
                 'floating_point_tolerance_used_to_certify_theorem_inequalities',
                 'all_smaller_even_root_moduli_checked', 'all_odd_root_extinction_asserted',
                 'odd_local_seed_reachability_asserted', 'ordinary_lychrel_existence_asserted',
                 'new_raw_scan_performed'):
        assert character[flag] is False, flag
    check_long_orbit(long_orbit)
    return source_count


def check_long_orbit(data):
    assert data['status'] == 'long_orbit_extinction_exact_controls_passed'
    assert data['summary'] == {
        'primitive_even_characters': 5, 'exact_gauss_identities': 65,
        'exact_extension_averages': 252, 'exact_time_orthogonality_checks': 42,
        'exact_prefix_fourier_checks': 24}
    assert data['theorem'] == {
        'qualifying_modulus_cutoff': 'N>=2^128', 'simple_length_condition': 'L>=N/16',
        'root_visit_parity': 'either even or odd', 'extinction_boundary': 'at most J-1',
        'odd_root_family_application': 'N=6661^k; k=1 modulo 4; k>=13'}
    assert data['exact_constants']['threshold_power_of_two'] == 128
    assert data['exact_constants']['memory_coefficient_margin'] == '877/199680'
    assert data['exact_constants']['counting_coefficient_margin'] == '7999/536870912'
    for flag in ('mathematical_proof_written', 'arbitrary_prior_boundary_histories_allowed',
                 'third_normalized_reset_under_hypotheses_proved',
                 'fourth_avoiding_prefix_chain_excluded_under_hypotheses'):
        assert data[flag] is True, flag
    for flag in ('finite_controls_used_as_unbounded_proof', 'floating_point_arithmetic_used',
                 'all_qualifying_odd_bases_extinction_asserted',
                 'odd_local_window_unreachability_asserted', 'small_6661_exponents_1_5_9_replayed',
                 'new_raw_tail_replay_performed', 'large_reference_orbit_enumerated',
                 'inherited_test_suites_rerun', 'unrestricted_auxiliary_termination_asserted',
                 'ordinary_lychrel_existence_asserted'):
        assert data[flag] is False, flag


def check_review_bindings():
    total = 0
    pattern = r'\|\s*`?([^|`\n]+?)`?\s*\|\s*`?([0-9a-f]{64})`?\s*\|'
    for name in REVIEWS:
        bindings = re.findall(pattern, (ROOT/name).read_text())
        assert len(bindings) >= 3, name
        for source, expected_hash in bindings:
            source = source.strip()
            assert digest(source) == expected_hash, (name, source)
            total += 1
    return total


def expected():
    old = inherited()
    sources = check_reports()
    reviews = check_review_bindings()
    names = inventory()-{MANIFEST}
    additions = names-old
    check_text(additions | OVERVIEWS)
    subprocess.run(['git', 'diff', '--check'], cwd=ROOT, check=True)
    return {
        'status': 'character_pulse_delta_checkpoint_verified',
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_direct_bindings': 2083,
        'preserved_unique_non_overview_paths': 2072, 'scope': SCOPE,
        'inherited_baseline_tests': 1254, 'inherited_previous_delta_tests': [28, 21, 14, 7],
        'inherited_suites_rerun': False, 'new_unittest_modules': [],
        'source_bound_validation_reports': len(REPORTS),
        'validation_source_bindings_checked': sources,
        'historical_raw_replays_rerun_at_integration': False,
        'reviewed_source_bindings_checked': reviews,
        'proof_reviews_sha256': {name: digest(name) for name in REVIEWS},
        'paper': PAPER, 'paper_sha256': digest(PAPER),
        'integration_audit': AUDIT, 'integration_audit_sha256': digest(AUDIT),
        'validation_reports_sha256': {name: digest(name) for name in REPORTS},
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
        assert saved == data, 'checkpoint no longer matches source bindings, scope, or inventory'
    print(json.dumps({'status': data['status'], 'manifest': MANIFEST,
                      'manifest_sha256': digest(MANIFEST), 'new_files': len(data['new_files']),
                      'validation_reports': len(REPORTS), 'preserved_bindings': 2083}))


if __name__ == '__main__':
    main()
