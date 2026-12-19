"""Freeze the prior checkpoint and independently audit the new small witnesses."""
import argparse
from collections import Counter, defaultdict, deque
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
from scripts.verify_odd_summary_dwell_and_head_trap import q, summary, digits

BASELINE = 'results/odd_kernel_jump_provenance_verification.json'
BASELINE_SHA = 'ac3675d7ba68f8c7c89e84032d9117db9abe5f2408478fba41ee7ea708ccd6c1'
MANIFEST = 'results/odd_kernel_dwell_provenance_verification.json'
PAPER = 'docs/odd-kernel-dwell-provenance-continuation.md'
OVERVIEWS = {'README.md', 'docs/experiments.md'}
REPORTS = ('results/odd_summary_dwell_and_head_trap.json',
           'results/odd_summary_two_predecessor_witnesses.json',
           'results/critical_prefix_entry_languages.json',
           'results/critical_prefix_two_predecessor_projection.json',
           'results/critical_prefix_two_predecessor_projection_review.json')
ADDITIONS = {PAPER, MANIFEST, 'scripts/check_odd_kernel_dwell_provenance.py',
    'docs/odd-summary-dwell-and-head-trap.md',
    'scripts/verify_odd_summary_dwell_and_head_trap.py',
    'docs/odd-summary-two-predecessor-witnesses.md',
    'scripts/verify_odd_summary_two_predecessor_witnesses.py',
    'docs/critical-prefix-entry-languages.md',
    'scripts/explore_critical_prefix_entry_languages.py',
    'docs/critical-prefix-two-predecessor-projection.md',
    'scripts/verify_critical_prefix_two_predecessor_projection.py',
    'scripts/review_critical_prefix_two_predecessor_projection.py'} | set(REPORTS)


def read(path):
    return json.loads((ROOT/path).read_text())


def value(ds, b):
    assert all(type(d) is int and 0 <= d < b for d in ds)
    return sum(d*b**i for i, d in enumerate(ds))


def label(ds, b):
    return ''.join(map(str, summary(value(ds, b), len(ds), b)))


def replay(words, b, edge):
    x, n = value(words[0], b), len(words[0])
    for expected in words[1:]:
        nxt = q(x, n, b)
        assert nxt is not None
        x, n = nxt
        assert digits(x, n, b) == expected
    assert len(words) == 4
    assert edge == [len(words[2]) % 2, label(words[2], b), label(words[3], b)]


def affine_review(records):
    counts = Counter()
    for rec in records:
        b, lower = rec['base'], rec['lower']
        words = [[tuple(d) for d in word] for word in rec['words']]

        def legal(d):
            for a, c in (d, (b[0]-d[0], b[1]-1-d[1])):
                assert a >= 0 and a*lower+c >= 0
                counts['affine_digit_inequalities'] += 1

        def add(word, carry, initial):
            assert len(carry) == len(word)+1 and carry[0] == initial
            assert set(carry) <= {0,1}
            out = []
            for j, (u, v) in enumerate(zip(word, word[::-1])):
                d = (u[0]+v[0]-b[0]*carry[j+1],
                     u[1]+v[1]+carry[j]-b[1]*carry[j+1])
                legal(d)
                out.append(d)
                counts['symbolic_columns'] += 1
            return out

        for word in words:
            for d in word:
                legal(d)
        for j, traces in enumerate(rec['map_carries']):
            v = add(words[j], traces['first'], 0)
            assert traces['first'][-1] == 0
            y = add(v, traces['second'], 1)
            assert y+[(0,traces['second'][-1])] == words[j+1]
        for j, key in ((2,'source_summary_carries'),(3,'target_summary_carries')):
            bits = []
            for alpha, traces in enumerate(rec[key]):
                v = add(words[j], traces['first'], alpha)
                bits.append(traces['first'][-1])
                for beta, carry in enumerate(traces['second']):
                    add(v, carry, beta)
                    bits.append(carry[-1])
            assert ''.join(map(str,bits)) == rec['edge'][j-1]
        for parameter in (lower, lower+1, 10**18):
            base = b[0]*parameter+b[1]
            concrete = [[a*parameter+c for a,c in word] for word in words]
            replay(concrete, base, rec['edge'])
            counts['affine_integer_trajectory_replays'] += 1
    counts['unbounded_affine_certificates'] = len(records)
    return counts


def small_prefix_review(data):
    saved = data['base_five_complete_graph']
    b, p = 5, 3
    words = list(product(range(9), repeat=p))
    assert [list(w) for w in words] == saved['graph_vertices_lexicographic']
    index = {word:i for i,word in enumerate(words)}
    tails = (((0,0),(0,)), ((0,1),(0,3)), ((1,0),(1,4)), ((1,1),(4,)))
    edges, incoming, graph = [], defaultdict(set), {}
    for word in words:
        outputs = {}
        for bits, tail in tails:
            low = [min(x, b-1) for x in word]
            high = [x-y for x,y in zip(word,low)]
            ds = low+list(tail)+high[::-1]
            nxt = q(value(ds,b), len(ds), b)
            if nxt is not None:
                out = digits(*nxt,b)
                target = tuple(out[j]+out[-1-j] for j in range(p))
                outputs.setdefault(target,bits)
        graph[word] = set(outputs)
        for target,bits in sorted(outputs.items()):
            edges.append([index[word],index[target],list(bits)])
            incoming[target].add(word)
    assert edges == saved['graph_edges'] and len(edges) == 850
    target = tuple(saved['target'])
    basin, queue = {target}, deque([target])
    while queue:
        for word in incoming[queue.popleft()]-basin:
            basin.add(word)
            queue.append(word)
    assert sorted(index[w] for w in basin) == saved['target_basin_vertices']
    assert len(basin) == 74 and graph[target] & basin == {target}
    core = basin-{target}
    while True:
        after = {word for word in core if graph[word] & core}
        if after == core:
            break
        core = after
    assert len(core) == 50 and sorted(index[w] for w in core) == saved['cycle_core_vertices']
    for witness in saved['witnesses']:
        ds = witness['source_digits_low_first']
        x = value(ds,b)
        assert x == witness['source_value']
        nxt = q(x,len(ds),b)
        assert list(nxt) == [witness['output_value'],witness['output_width']]
        out = digits(*nxt,b)
        assert out == witness['output_digits_low_first']
        assert [out[j]+out[-1-j] for j in range(p)] == witness['output_pairs']
    return {'whole_integer_edge_or_undefined_replays':len(words)*len(tails),
            'prefix_vertices':len(words), 'prefix_edges':len(edges),
            'saved_full_word_witness_replays':len(saved['witnesses'])}


def language_count_review(data):
    nodes_checked = 0
    for rec in data['bounded_languages']:
        nodes = rec['nodes']
        assert nodes[:2] == [[],[]]
        counts = [0,1]
        for i, node in enumerate(nodes[2:],2):
            assert node == sorted(node) and len({a for a,_ in node}) == len(node)
            assert all(0 <= a <= 2*rec['base']-2 and 0 <= child < i for a,child in node)
            counts.append(sum(counts[child] for _,child in node))
        assert [counts[root] for root in rec['avoiding_roots'][1:]] == [r['count'] for r in rec['layers']]
        assert counts[rec['union_root']] == rec['avoiding_union_count']
        assert counts[rec['fixed_root']] == 2
        assert [counts[root] for root in rec['core_roots']] == rec['core_counts']
        nodes_checked += len(nodes)
    return nodes_checked


def projection_review(producer, reviewer):
    assert producer['status'] == 'passed'
    assert reviewer['status'] == 'independent_critical_prefix_two_row_projection_verified'
    for key in ('compatible_two_step_finite_orbit_asserted','bounded_entry_delay_asserted',
                'short_kernel_return_exclusion_asserted'):
        assert producer[key] is False
    for key in ('producer_imported','producer_results_used_to_compute_or_select_languages',
                'height_or_carry_alignment_filter_used','unbounded_theorem_proved_by_this_finite_check',
                'compatible_two_map_finite_tail_asserted','short_kernel_return_exclusion_asserted'):
        assert reviewer[key] is False
    assert reviewer['both_inverse_rows_rebuilt_from_raw_digit_equations']
    assert reviewer['all_terminal_raw_states_accept']
    assert reviewer['complete_projected_languages_compared']
    assert reviewer['totals'] == {'bases':22, 'projected_words':147,
                                  'reachable_raw_product_states':14170}
    independent = {r['base']:r for r in reviewer['controls']}
    rows = producer['complete_bounded_projection_controls']
    assert len(rows) == 10 and sum(r['count'] for r in rows) == 60
    closures = 0
    for row in rows:
        b = row['base']
        assert row['count'] == 3*(row['preceding_unequal_run']+1)
        controls = row['constructive_and_literal_controls']
        assert sorted(r['intermediate'] for r in controls) == independent[b]['projected_words']
        assert row['raw_product_states'] == independent[b]['reachable_raw_product_states']
        for control in controls:
            for key, source, target in (('first_edge',control['predecessor'],control['intermediate']),
                                        ('final_edge',control['intermediate'],row['target'])):
                edge = control[key]
                ds = edge['source_digits_low_first']
                assert [ds[i]+ds[-1-i] for i in range(len(source))] == source
                nxt = q(value(ds,b),len(ds),b)
                assert nxt is not None
                out = digits(*nxt,b)
                assert out == edge['output_digits_low_first']
                assert [out[i]+out[-1-i] for i in range(len(target))] == target
                closures += 1
    inequality_count = 0
    certificate = producer['uniform_constructive_inequalities']
    assert len(certificate['cases']) == 16
    cases = set()
    for case in certificate['cases']:
        f, r, a, d = (case[k] for k in ('f','parity','a','d'))
        cases.add((f,r,a,d))
        D = (r-a) % 2
        assert case['D'] == D
        lo, hi = int(f == 0 and r == 0), [1,0 if f == 0 and r == 0 else -1]
        assert case['q_lower'] == lo and case['q_upper'] == hi
        exprs = {'u':[f,1,(r+a-D)//2], 'v':[f,1,(r-a+D)//2],
                 'x':[f+2*d,1,(r-a-D)//2+d]}
        for label, (am,aq,c) in list(exprs.items()):
            exprs['upper-'+label] = [(4 if label == 'x' else 2)-am,-aq,-c]
        assert {z['label']:z['expression'] for z in case['inequalities']} == exprs
        for check in case['inequalities']:
            am,aq,c = check['expression']
            lower = [am,aq*lo+c] if aq >= 0 else [am+aq*hi[0],c+aq*hi[1]]
            assert lower == check['minimum']
            assert lower[0] >= 0 and 4*lower[0]+lower[1] >= 0
            inequality_count += 1
    assert cases == set(product((0,1),repeat=4))
    assert certificate['root_digit_inequalities'] == [[2,-2],[1,-2],[0,2],[1,2]]
    assert closures == 120 and inequality_count == 96
    return {'projection_producer_bases':10, 'projection_producer_words':60,
        'projection_independent_review_bases':22, 'projection_independent_review_words':147,
        'projection_raw_product_states_in_independent_review':14170,
        'projection_separate_integer_edge_closures_replayed':closures,
        'projection_unbounded_constructor_inequalities_rechecked':inequality_count+4}


def evidence():
    dwell, ancestry, critical, projection, projection_audit = [read(p) for p in REPORTS]
    for path, payload in zip(REPORTS,(dwell,ancestry,critical,projection,projection_audit)):
        for source, expected in payload['source_sha256'].items():
            assert digest(source) == expected, (path,source)
    assert dwell['status'] == 'summary_dwell_and_image_head_trap_verified'
    total = Counter()
    for row in dwell['complete_controls']:
        total.update(row['counts'])
    assert total == {'complete_radial_profiles':102984, 'independent_summary_comparisons':102984,
        'exact_head_drift_controls':49163, 'actual_image_terminal_traps':2568,
        'zero_inward_carry_traps':392, 'actual_image_000011_transitions':155,
        'surviving_000011_zero_head_resets':145}
    assert dwell['image_head_trap_maximum_further_defined_maps'] == 3
    assert dwell['terminal_witnesses']['3']['base'] == 11
    assert dwell['eventual_H_only_infinite_orbit_requires_head_b_minus_3']
    assert dwell['surviving_actual_image_000011_transition_resets_head_to_zero']
    for key in ('finite_seed_infinite_Q_orbit_constructed','arbitrary_Q_termination_proved',
                'dwell_bound_optimality_asserted','full_return_horizon_exclusion_proved',
                'ordinary_Lychrel_existence_asserted'):
        assert dwell[key] is False
    assert ancestry['status'] == 'passed'
    union = ancestry['exact_union_over_bases']
    assert union['base'] == 19 and union['exact_edges'] == 30
    assert union['source_parity_counts'] == {'0':15,'1':15}
    for row in union['records']:
        replay(row['words'],19,row['edge'])
    for row in ancestry['finite_prefix_cases']:
        replay(row['words'],16*row['t']+3,row['edge'])
    assert len(ancestry['finite_prefix_cases']) == 10
    assert ancestry['both_previously_missing_edges_attained_in_every_base']
    for key in ('all_30_edges_attained_in_every_base_asserted','arbitrary_path_attainment_asserted',
                'exact_greater_predecessor_depth_asserted','universal_D4_return_exclusion_asserted'):
        assert ancestry[key] is False
    review = dict(affine_review(ancestry['uniform_missing_edge_affine_certificates']))
    review['literal_union_and_finite_prefix_trajectory_replays'] = 40
    assert ancestry['additional_integer_controls']['integer_trajectory_checks'] == 50
    assert [r['base'] for r in critical['bounded_languages']] == [5,51,147,515]
    assert all(r['depth_cap'] == 12 and len(r['layers']) == 12 for r in critical['bounded_languages'])
    assert [r['avoiding_union_count'] for r in critical['bounded_languages'][2:]] == [69918335,469089279]
    for rec in critical['bounded_languages'][2:]:
        assert len(rec['core_counts']) == 12 and rec['core_counts'][-1] == 0
        assert all(r['overlap_with_previous_avoiding_union'] == 0 for r in rec['layers'])
    for key in ('all_odd_bases_finite_entry_rank_asserted','short_kernel_critical_crossing_excluded',
                'ordinary_lychrel_existence_asserted'):
        assert critical[key] is False
    assert critical['base_five_complete_graph']['single_compatible_temporal_orbit_asserted'] is False
    review.update(small_prefix_review(critical))
    review['saved_language_DAG_nodes_counted'] = language_count_review(critical)
    review['large_inverse_language_products_replayed'] = False
    review.update(projection_review(projection,projection_audit))
    return review


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args = parser.parse_args()
    assert digest(BASELINE) == BASELINE_SHA
    prior = read(BASELINE)
    assert preserve(prior) == 2477
    old = set(prior['inherited_non_overview_files_sha256']) | set(prior['new_files_sha256']) | OVERVIEWS | {BASELINE}
    actual, expected = inventory() | {MANIFEST}, old | ADDITIONS
    assert actual == expected, {'missing':sorted(expected-actual), 'extra':sorted(actual-expected)}
    review = evidence()
    check_text((ADDITIONS-{MANIFEST}) | OVERVIEWS)
    subprocess.run(['git','diff','--check'],cwd=ROOT,check=True)
    result = {'status':'odd_kernel_dwell_provenance_verified',
        'baseline':BASELINE,'baseline_sha256':BASELINE_SHA,
        'preserved_non_overview_direct_bindings':2477,
        'paper':PAPER,'paper_sha256':digest(PAPER),
        'new_reports_sha256':{p:digest(p) for p in REPORTS},
        'inherited_non_overview_files_sha256':{p:digest(p) for p in sorted(old-OVERVIEWS)},
        'new_files_sha256':{p:digest(p) for p in sorted(ADDITIONS-{MANIFEST})},
        'overview_documents_sha256':{p:digest(p) for p in sorted(OVERVIEWS)},
        'new_files':sorted(ADDITIONS-{MANIFEST}),
        'independent_integration_review':review,
        'scope':{'width_independent_summary_dwell_bounds':True,
            'actual_image_head_b_minus_2_terminal_within_three_maps_all_odd_b_ge11':True,
            'eventual_high_summary_infinite_tail_forces_head_b_minus_3':True,
            'surviving_000011_to_000000_resets_head_to_zero':True,
            'two_predecessor_30_edge_union_over_bases_sharp':True,
            'both_previous_missing_edges_attained_in_every_b16t3':True,
            'all_30_edges_uniformly_attained_in_each_base_asserted':False,
            'base5_necessary_prefix_entry_delay_unbounded':True,
            'base5_arbitrary_delay_actual_orbit_constructed':False,
            'base147_and_515_first12_avoiding_layer_union_acyclic':True,
            'exact_3_times_ell_plus_1_intermediate_projection_all_positive_odd_b_gt5':True,
            'uniform_projection_constructor_all_m_ge4':True,
            'projection_two_edges_claimed_temporally_compatible':False,
            'unbounded_inverse_language_acyclicity_proved':False,
            'full_return_horizon_exclusion':False,
            'arbitrary_Q_termination_proved':False,
            'new_ordinary_Lychrel_construction':False,
            'broader_research_goal_remains_active':True},
        'review_roles':{
            'dwell_and_terminal_head':'Root author; separate theory and arithmetic agents independently audit all widths, neutral boundary and zero-head reset; integer profile controls use independent reversal arithmetic.',
            'two_predecessor_witnesses':'Separate author; theory replays all producer certificates; root independently checks saved symbolic carry equations over whole half-lines and literal trajectories.',
            'critical_prefix_languages':'Separate author; root and theory audit existential finite-tail closure and independently reconstruct the complete base-five graph; large DAG counts are audited without repeating products.',
            'critical_prefix_projection':'Theory author; root and arithmetic independently audit necessity and uniform sufficiency. Separate reviewer uses raw two-row equations in 22 bases, with no height/alignment filter; root rechecks all symbolic constructor inequalities and 120 literal edge closures.'},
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
    print(json.dumps({'status':result['status'],'preserved_bindings':2477,
        'new_files_excluding_manifest':len(ADDITIONS)-1,'independent_review':review}))


if __name__ == '__main__':
    main()
