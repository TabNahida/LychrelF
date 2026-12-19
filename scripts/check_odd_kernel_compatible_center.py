"""Freeze inherited evidence and audit compatible-center certificates."""
import argparse
from collections import Counter
from datetime import datetime, timezone
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.check_scalar_pulse_checkpoint import check_text, digest, inventory
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/odd_kernel_dwell_provenance_verification.json'
BASELINE_SHA = 'dd311dece7f74b54411ebdb6a7c7b59b13c140e330f2d519dfdd7518b9e35f0d'
PAPER = 'docs/odd-kernel-compatible-center-continuation.md'
MANIFEST = 'results/odd_kernel_compatible_center_verification.json'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
REPORTS = ('results/critical_prefix_actual_two_step_attainment.json',
           'results/compact_unbounded_critical_jumps.json',
           'results/compact_unbounded_critical_jumps_review.json',
           'results/odd_persistent_head_second_pair.json')
ADDITIONS = {PAPER, MANIFEST, 'scripts/check_odd_kernel_compatible_center.py',
    'docs/critical-prefix-actual-two-step-attainment.md',
    'scripts/verify_critical_prefix_actual_two_step_attainment.py',
    'docs/compact-unbounded-critical-jumps.md',
    'scripts/verify_compact_unbounded_critical_jumps.py',
    'scripts/review_compact_unbounded_critical_jumps.py',
    'docs/odd-persistent-head-second-pair.md',
    'scripts/verify_odd_persistent_head_second_pair.py'} | set(REPORTS)


def read(path):
    return json.loads((ROOT/path).read_text())


def value(ds, b):
    assert all(type(d) is int and 0 <= d < b for d in ds)
    return sum(d*b**i for i, d in enumerate(ds))


def radial(ds):
    return [ds[i]+ds[-1-i] for i in range(len(ds)//2)]


def q_columns(ds, b):
    """Digit arithmetic independent of the actual-attainment integer oracle."""
    value(ds, b)
    first, second, c, d = [], [], [0], [1]
    for i in range(len(ds)):
        carry, digit = divmod(ds[i]+ds[-1-i]+c[-1], b)
        first.append(digit)
        c.append(carry)
    assert c[-1] == 0
    for i in range(len(ds)):
        carry, digit = divmod(first[i]+first[-1-i]+d[-1], b)
        second.append(digit)
        d.append(carry)
    assert set(c+d) <= {0, 1}
    return second+[d[-1]], {'first':c, 'second':d}


def raw_path(output, traces, p):
    n = len(output)-1
    c, d = traces['first'], traces['second']
    return [[c[i], c[n-i], d[i], d[n-i], output[n-i]] for i in range(p+1)]


def affine_review(certificate):
    """Reconstruct each affine expression before checking its half-line bound."""
    count = 0

    def bound(saved, expression):
        nonlocal count
        a, c = expression
        assert saved == {'expression':list(expression), 'slope':a, 'value_at_four':4*a+c}
        assert a >= 0 and 4*a+c >= 0
        count += 1

    def digit(saved, expression):
        a, c = expression
        assert len(saved) == 2
        bound(saved[0], expression)
        bound(saved[1], (2-a, -c))

    assert certificate['domain'] == 'all integer m>=4'
    cases = set()
    for rec in certificate['cases']:
        kind, a, d = rec['critical_class'], rec['a'], rec['d']
        cases.add((kind, a, d))
        f, delta = int(kind == 'A'), a ^ d
        c = ((1, -a) if d == 0 else (2, 0)) if f else ((0, 0) if d == 0 else (1, 1-a))
        v, o = ((2, -delta), (2, -2*delta)) if f else ((0, delta), (0, 2*delta))
        endpoints = ((2, -1), (1, -1)) if f else ((0, 1), (1, 1))
        assert (rec['f'], rec['delta']) == (f, delta)
        assert [rec[k] for k in ('center', 'first_residue', 'second_residue')] == [list(x) for x in (c, v, o)]
        assert (2*c[0]-2*d, 2*c[1]+a-d) == v
        assert (2*v[0]-2*f, 2*v[1]) == o
        for name, expression in zip(('c', 'v', 'o'), (c, v, o)):
            digit(rec['digit_bounds'][name], expression)
        assert len(rec['endpoint_checks']) == 2
        for saved, k in zip(rec['endpoint_checks'], endpoints):
            assert saved['k'] == list(k) and saved['required_first_carry'] == f
            digit(saved['digit_bounds'], k)
            gap = (o[0]+k[0]-2, o[1]+k[1]-1) if f else (2-o[0]-k[0], -1-o[1]-k[1])
            bound(saved['carry_gap'], gap)
    assert len(certificate['cases']) == 8 and cases == set(product(('A', 'D'), (0, 1), (0, 1)))
    empty = certificate['empty_center_obstruction']
    assert len(empty) == 2
    for rec, expected in zip(empty, (('A',0,(1,-1),0,(2,-2),1), ('D',1,(1,1),1,(0,2),0))):
        kind, incoming, k, outgoing, residue, required = expected
        assert rec['critical_class'] == kind and rec['incoming'] == incoming
        assert rec['digit'] == list(k) and rec['actual_first_carry'] == outgoing
        assert rec['required_first_carry'] == required != outgoing
        assert rec['residual_digit'] == list(residue)
        assert (2*k[0]-2*outgoing, 2*k[1]+incoming-outgoing) == residue
        digit(rec['residual_bounds'], residue)
    assert count == 100
    return count


def attainment_review(data):
    assert data['status'] == 'passed'
    assert data['actual_projection_equal_to_frozen_list'] and data['endpoint_N_empty_center_impossible']
    for key in ('all_initial_widths_attained_asserted', 'compatible_longer_paths_asserted',
                'short_kernel_ancestry_asserted', 'ordinary_lychrel_claim_asserted'):
        assert data[key] is False
    inequalities = affine_review(data['uniform_center_certificate'])
    saved = data['independent_integer_controls']
    assert digest(saved['frozen_source']) == saved['frozen_source_sha256']
    frozen = {row['base']:row for row in read(saved['frozen_source'])['complete_bounded_projection_controls']}
    assert [row['base'] for row in saved['bases']] == [51,65,75,147,515]
    count, maps, columns, fresh = 0, 0, 0, 0
    for row in saved['bases']:
        b, p = row['base'], row['target_pair_count']
        prior = frozen[b]
        assert p == prior['first_critical_index']+2
        assert len(row['controls']) == 3*(row['ell']+1) == prior['count']
        for rec in row['controls']:
            source = prior['constructive_and_literal_controls'][rec['frozen_word_index']]
            W, C, T = source['predecessor'], source['intermediate'], prior['target']
            assert rec['source_pair_prefix'] == W and rec['intermediate_prefix'] == C
            words = [s['digits_low_first'] for s in rec['states']]
            assert [len(w) for w in words] == [2*p+1,2*p+2,2*p+3]
            for state, word in zip(rec['states'], words):
                assert state['value'] == value(word,b) and state['retained_width'] == len(word)
            for i, path_key in enumerate(('first_raw_carry_path','second_raw_carry_path')):
                output, traces = q_columns(words[i], b)
                assert output == words[i+1]
                assert raw_path(output,traces,p) == rec[path_key]
                maps += 1
                columns += 2*len(words[i])
            assert rec['first_raw_carry_path'] == source['constructive_carry_states']
            assert [radial(w) for w in words] == rec['radial_profiles']
            assert radial(words[0])[:p] == W and radial(words[1])[:p] == C and radial(words[2])[:p] == T
            for profile, claimed in zip(rec['radial_profiles'],rec['exact_stationary_prefix_lengths']):
                prefix = next((i for i in range(p) if profile[i] != T[i]),p)
                assert min(claimed,p) == prefix
            a,d,e,f,k = rec['first_terminal_state']
            c, v, o = rec['source_tail_digit'], rec['tail_first_residue'], rec['tail_second_residue']
            assert words[0][p] == c and e == f
            assert 2*c+a == d*b+v and 2*v+e == f*b+o
            assert words[1][p:-p] == rec['next_tail_digits'] == [o,k]
            assert (o+k >= b) if f else (o+k <= b-2)
            assert rec['fresh_target_entry_at_second_map'] == rec['second_map_crosses_critical_cut'] == (C != T)
            assert rec['target_retention_at_second_map'] == (C == T)
            if C != T:
                assert rec['exact_stationary_prefix_lengths'][1] <= p-3
                assert rec['exact_stationary_prefix_lengths'][2] >= p
            fresh += C != T
            count += 1
    assert (count,maps,columns,fresh) == (42,84,3828,37)
    assert [saved[k] for k in ('controls','literal_Q_maps','literal_addition_columns','fresh_entries','retentions')] == [42,84,3828,37,5]
    return {'center_affine_half_line_inequalities':inequalities, 'actual_two_map_histories_replayed':count,
            'actual_attainment_digit_Q_maps_replayed':maps, 'actual_attainment_columns_replayed':columns}


def compact_review(author, reviewer):
    assert author['status'] == 'compact_unbounded_critical_jumps_verified'
    assert reviewer['schema'] == 'compact-critical-prefix-jump-independent-review-v1'
    assert author['unbounded_actual_image_jump_across_bases_proved'] and author['initial_width_logarithmic_in_base']
    for key in ('full_root_cycle_enumerated','whole_integer_oracle_used_by_author',
                'unbounded_claim_inferred_from_finite_controls','fixed_base_unbounded_jump_asserted',
                'short_kernel_ancestry_asserted','finite_seed_infinite_Q_orbit_asserted',
                'ordinary_Lychrel_construction_asserted'):
        assert author[key] is False
    assert reviewer['short_kernel_ancestry_asserted'] is False
    assert [r['nu'] for r in author['controls']] == [9,33,57,105,249]
    assert [r['nu'] for r in reviewer['controls']] == [9,33,57,105]
    assert (author['author_digit_Q_maps'],author['author_digit_addition_columns']) == (10,3734)
    assert (reviewer['literal_Q_maps'],reviewer['literal_addition_columns']) == (8,1720)
    index = {r['nu']:r for r in reviewer['controls']}
    shared = ('base','half_base','target_pair_count','reference_states','reference_symbols',
              'intermediate_prefix','source_pair_prefix','heights','lifted_rhos','raw_source_path',
              'radial_profiles','exact_prefix_lengths','centers','full_root_cycle_enumerated')
    compared, columns = 0, 0
    for row in author['controls']:
        nu, b, p = row['nu'], row['base'], row['target_pair_count']
        assert b == 5*2**nu-5 and p == nu+2
        assert row['exact_prefix_lengths'] == [0,0,p] and row['full_root_cycle_enumerated'] is False
        words = row['words_low_first']
        assert [len(w) for w in words] == [2*nu+5,2*nu+6,2*nu+7]
        for i, traces in enumerate(row['addition_carries']):
            assert q_columns(words[i],b) == (words[i+1],traces)
            columns += 2*len(words[i])
        if nu in index:
            other = index[nu]
            for key in shared:
                assert row[key] == other[key], (nu,key)
            assert words == [s['digits_low_first'] for s in other['states']]
            for word, state in zip(words,other['states']):
                assert value(word,b) == int(state['value_hex'],16) and len(word) == state['retained_width']
                compared += 1
    assert compared == 12 and columns == 3734
    return {'compact_independent_implementations_compared_words':compared,
            'compact_author_digit_columns_replayed':columns, 'compact_independent_integer_maps_bound':8}


def second_pair_review(data):
    assert data['status'] == 'persistent_head_second_pair_controls_verified'
    assert data['finite_trap_head_change_bound'] == {'19_21_23':7,'odd_b_at_least_25':6}
    assert data['integer_Q_and_column_carries_compared'] and data['complete_radial_classes_in_stated_finite_scope']
    for key in ('shared_dynamics_or_stationary_ray_imported','unbounded_proof_inferred_from_finite_controls',
                'finite_head_exit_bound_claimed_optimal','second_pair_eventual_constancy_proved',
                'auxiliary_Q_termination_proved','short_kernel_return_exclusion_proved',
                'ordinary_Lychrel_existence_asserted'):
        assert data[key] is False
    totals = Counter()
    for row in data['controls']:
        totals.update(row['counts'])
    assert dict(totals) == data['totals'] == {'source_radial_profiles':59839,
        'persistent_head_images':29913, 'independent_column_comparisons':29913,
        'finite_head_exit_bounds':10355, 'exact_second_pair_recurrences':24634,
        'image_adjacency_bounds_at_b_plus_3':1232, 'exact_third_pair_trap_recurrences':416,
        'two_interval_implications':14682}
    witness = data['repeated_nonconstant_second_pair_cycle']
    assert witness['base'] == 19 and witness['infinite_orbit_asserted'] is False
    assert witness['initial_digits_low_first'] == [16,18,0,13,0,6,0]
    records = witness['records']
    assert len(records) == 14
    for i, rec in enumerate(records):
        word = rec['digits_low_first']
        assert rec['time'] == i and rec['width'] == len(word)
        assert value(word,19) == rec['value'] and radial(word)[:3] == rec['first_three_pairs']
        if i:
            assert q_columns(records[i-1]['digits_low_first'],19)[0] == word
    assert [rec['first_three_pairs'][0] for rec in records[1:]] == [16]*12+[15]
    assert [rec['first_three_pairs'][1] for rec in records[1:13]] == [25,27,32,24,25,27,32,24,26,30,20,17]
    return {'second_pair_profile_controls_bound':59839, 'second_pair_finite_cycle_witness_maps_replayed':13}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args = parser.parse_args()
    assert digest(BASELINE) == BASELINE_SHA
    prior = read(BASELINE)
    assert preserve(prior) == 2494
    old = set(prior['inherited_non_overview_files_sha256']) | set(prior['new_files_sha256']) | OVERVIEWS | {BASELINE}
    actual, expected = inventory() | {MANIFEST}, old | ADDITIONS
    assert actual == expected, {'missing':sorted(expected-actual), 'extra':sorted(actual-expected)}
    reports = [read(path) for path in REPORTS]
    for path, report in zip(REPORTS,reports):
        for source, sha in report['source_sha256'].items():
            assert digest(source) == sha, (path,source)
    review = attainment_review(reports[0])
    review.update(compact_review(reports[1],reports[2]))
    review.update(second_pair_review(reports[3]))
    check_text((ADDITIONS-{MANIFEST}) | OVERVIEWS)
    subprocess.run(['git','diff','--check'],cwd=ROOT,check=True)
    result = {'status':'odd_kernel_compatible_center_verified',
        'baseline':BASELINE, 'baseline_sha256':BASELINE_SHA,
        'preserved_non_overview_direct_bindings':2494,
        'paper':PAPER, 'paper_sha256':digest(PAPER),
        'new_reports_sha256':{p:digest(p) for p in REPORTS},
        'inherited_non_overview_files_sha256':{p:digest(p) for p in sorted(old-OVERVIEWS)},
        'new_files_sha256':{p:digest(p) for p in sorted(ADDITIONS-{MANIFEST})},
        'overview_documents_sha256':{p:digest(p) for p in sorted(OVERVIEWS)},
        'new_files':sorted(ADDITIONS-{MANIFEST}),
        'independent_integration_review':review,
        'scope':{'all_critical_prefix_projected_intermediates_attained_by_actual_two_map_histories':True,
            'one_digit_center_uniformly_sufficient':True,
            'endpoint_N_minimum_width_2p_plus_1_within_initial_width_ge2p':True,
            'all_endpoint_minimum_widths_classified':False,
            'compact_actual_image_jumps_unbounded_across_bases':True,
            'compact_initial_width_logarithmic_in_base':True,
            'full_cycle_enumeration_needed_for_compact_family':False,
            'fixed_base_unbounded_jumps_asserted':False,
            'eventual_persistent_head_second_pair_two_interval_restriction':True,
            'actual_finite_nonconstant_second_pair_four_cycle_traversed_twice':True,
            'second_pair_eventual_constancy_proved':False,
            'arbitrary_longer_prefix_paths_attained':False,
            'compact_family_short_kernel_ancestry_asserted':False,
            'full_short_kernel_return_horizon_exclusion_proved':False,
            'finite_seed_infinite_Q_orbit_constructed':False,
            'arbitrary_Q_termination_proved':False,
            'new_ordinary_Lychrel_construction':False,
            'broader_research_goal_remains_active':True},
        'review_roles':{
            'actual_attainment':'Theory author; root and arithmetic review exact splice and uniform closure; separate integer controls are replayed by root digit arithmetic.',
            'compact_family':'Root author with digit producer; separate whole-integer reviewer reconstructs four controls; theory independently audits the all-parameter proof and novelty boundaries.',
            'persistent_second_pair':'Arithmetic author; theory and root audit recurrence, width guard and image-adjacency trap; integer and column controls are independent and root replays the finite cycle witness.'},
        'new_unit_test_suite_added':False,
        'new_mathematical_certificates_and_independent_controls_passed':True,
        'inherited_suites_rerun':False,
        'english_text_source_syntax_and_local_links_checked':True,
        'git_diff_check_passed':True}
    if args.write:
        result['verified_at_utc'] = datetime.now(timezone.utc).isoformat()
        (ROOT/MANIFEST).write_text(json.dumps(result,indent=2)+'\n')
    else:
        saved = read(MANIFEST)
        datetime.fromisoformat(saved.pop('verified_at_utc'))
        assert saved == result
    print(json.dumps({'status':result['status'],'preserved_bindings':2494,
        'new_files_excluding_manifest':len(ADDITIONS)-1,'independent_review':review}))


if __name__ == '__main__':
    main()
