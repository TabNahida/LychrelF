"""Preserve the prior checkpoint and audit new ancestry/head certificates."""
import argparse
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.check_scalar_pulse_checkpoint import check_text, digest, inventory
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/odd_kernel_compatible_center_verification.json'
BASELINE_SHA = 'd035fe259d4fe9fd9b5c0f621f55dfa4689ece7e2035c134f9fb86e0089b29a3'
PAPER = 'docs/odd-kernel-ancestry-and-head-stability-continuation.md'
MANIFEST = 'results/odd_kernel_ancestry_head_stability_verification.json'
OVERVIEWS = {'README.md','docs/experiments.md'}
REPORTS = ('results/base19_persistent_head_stability.json',
    'results/base19_persistent_head_stability_review.json',
    'results/base19_nonstationary_cycle_bound.json',
    'results/compact_constructor_ancestry_obstruction.json',
    'results/compact_prefix_ancestry_ceiling.json',
    'results/compact_prefix_ancestry_ceiling_review.json',
    'results/base19_finite_head_exit.json')
ADDITIONS = {PAPER,MANIFEST,'scripts/check_odd_kernel_ancestry_head_stability.py',
    'docs/base19-persistent-head-stability.md',
    'scripts/verify_base19_persistent_head_stability.py',
    'scripts/review_base19_persistent_head_stability.py',
    'docs/base19-nonstationary-cycle-bound.md',
    'scripts/verify_base19_nonstationary_cycle_bound.py',
    'docs/compact-constructor-ancestry-obstruction.md',
    'scripts/verify_compact_constructor_ancestry_obstruction.py',
    'docs/compact-prefix-ancestry-ceiling.md',
    'scripts/verify_compact_prefix_ancestry_ceiling.py',
    'scripts/review_compact_prefix_ancestry_ceiling.py',
    'docs/base19-finite-head-exit.md','scripts/verify_base19_finite_head_exit.py'} | set(REPORTS)


def read(path):
    return json.loads((ROOT/path).read_text())


def canonical_hash(value):
    return sha256(json.dumps(value,separators=(',',':')).encode()).hexdigest()


def audit_layer(layer):
    """Check the saved graph and its entire successive-deletion proof."""
    nodes, graph = layer['vertices'], layer['edges']
    assert len(nodes) == len(graph) == layer['vertex_count']
    assert nodes == sorted(nodes) and len({tuple(w) for w in nodes}) == len(nodes)
    assert all(len(w) == layer['radius'] and w[0] == 16 and all(0 <= x <= 36 for x in w) for w in nodes)
    assert all(row == sorted(set(row)) and all(0 <= v < len(nodes) for v in row) for row in graph)
    assert sum(map(len,graph)) == layer['edge_count']
    core = set(range(len(nodes)))
    for deleted in layer['removed_by_round']:
        expected = sorted(i for i in core if not (set(graph[i]) & core))
        assert deleted == expected and expected
        core.difference_update(deleted)
    assert all(set(graph[i]) & core for i in core)
    assert sorted(core) == layer['survivor_indices']
    assert len(core) == layer['survivor_count']
    assert len(layer['removed_by_round']) == layer['strict_pruning_rounds']
    return nodes,graph,core


def stability_review(author, reviewer):
    assert author['status'] == 'base19_persistent_head_stability_verified'
    assert reviewer['status'] == 'independent_base19_persistent_head_stability_verified'
    assert reviewer['producer_or_summary_api_imported'] is False
    assert reviewer['producer_results_used_to_construct_or_select_graphs'] is False
    assert reviewer['all_four_layers_compared_in_full']
    assert reviewer['all_width_temporal_stripping_and_normal_form_argument_reviewed']
    previous = {(16,x) for x in (23,24,25,27,32)}
    for layer, checked in zip(author['certificate']['layers'],reviewer['layers']):
        nodes,graph,core = audit_layer(layer)
        expected = previous if layer['radius'] == 2 else {w+(x,) for w in previous for x in range(37)}
        assert {tuple(w) for w in nodes} == expected
        assert canonical_hash(layer) == checked['full_raw_layer_sha256']
        for key in ('radius','vertex_count','edge_count','survivor_count','strict_pruning_rounds','survivor_edge_count'):
            assert layer[key] == checked[key]
        edges = [(i,j) for i in core for j in graph[i] if j in core]
        assert len(edges) == layer['survivor_edge_count']
        if layer['radius'] == 5:
            assert len(core) == 2060 and len(edges) == 4168
            assert all(nodes[j][:3] == [16,23,9] for _,j in edges)
        previous = {tuple(nodes[i]) for i in core}
    for key in ('arbitrary_temporal_paths_attained','source_width_bounded_in_theorem',
                'normal_form_initial_source_asserted_to_have_stationary_shell',
                'finite_seed_infinite_Q_orbit_constructed','arbitrary_Q_termination_proved',
                'other_base_stationarity_asserted','ordinary_Lychrel_existence_asserted'):
        assert author[key] is False
    return {'stability_graph_vertices_audited':6850,'stability_survivor_edges_targeting_S':4168}


def value(word,b=19):
    assert all(type(d) is int and 0 <= d < b for d in word)
    return sum(d*b**i for i,d in enumerate(word))


def integer_q(word,b=19):
    n = len(word)
    first = value(word,b)+value(word[::-1],b)
    assert first < b**n
    digits = []
    v = first
    for _ in word:
        v,d = divmod(v,b)
        digits.append(d)
    out = first+value(digits[::-1],b)+1
    result = []
    for _ in range(n+1):
        out,d = divmod(out,b)
        result.append(d)
    assert out == 0
    return result


def cycle_review(data):
    assert data['status'] == 'base19_pure_cycle_bound_verified'
    graph = data['complete_free_tail_graph']
    ranks, size = graph['ranks'], 37**3
    assert len(ranks) == graph['vertex_count'] == graph['vertices_eliminated'] == 4*size == 202612
    assert graph['edge_count'] == 210826 and graph['independent_raw_output_set_comparisons'] == 202612
    assert [max(ranks[i*size:(i+1)*size]) for i in range(4)] == [13,12,11,10]
    assert {str(k):v for k,v in sorted(Counter(ranks).items())} == graph['rank_histogram']
    boundary = data['finite_center_boundary_controls']
    assert len(boundary) == 24
    assert sum(row['radial_profiles'] for row in boundary) == data['finite_center_profiles_checked'] == 112560
    for row in boundary:
        n, second = row['initial_width'], row['initial_second_pair']
        assert row['radial_profiles'] == 37**(n//2-2)*(19 if n%2 else 1)
        assert sum(row['cycle_map_histogram'].values()) == row['radial_profiles']
        assert max(map(int,row['cycle_map_histogram'])) == row['maximum_cycle_maps']
        assert row['maximum_cycle_maps'] <= data['all_width_phase_map_upper_bounds'][str(second)]
    maps, columns = 0, 0
    cycle = [24,25,27,32]
    for phase, witness in enumerate(data['actual_witnesses']):
        records = witness['records']
        length = witness['consecutive_cycle_maps']
        assert length == [9,12,11,10][phase]
        for i,rec in enumerate(records):
            word = rec['digits_low_first']
            assert value(word) == rec['value'] and len(word) == rec['width']
            assert [word[j]+word[-1-j] for j in range(len(word)//2)] == rec['radial_profile']
            if i <= length:
                assert rec['radial_profile'][:2] == [16,cycle[(phase+i)%4]]
            if i:
                prev = records[i-1]['digits_low_first']
                assert integer_q(prev) == word
                maps += 1
                columns += 2*len(prev)
        assert records[-1]['radial_profile'][0] == 15
        assert witness['first_head_change_time'] == [12,15,14,13][phase]
    assert (maps,columns) == (54,1604)
    assert data['maximum_complete_four_map_traversals'] == 3 and data['maximum_traversal_count_attained']
    for key in ('phase_24_exact_optimum_map_count_asserted','SMT_used_in_proof_or_reproduction',
                'arbitrary_nonstationary_cycle_types_excluded','infinite_actual_Q_orbit_asserted','short_kernel_ancestry_asserted'):
        assert data[key] is False
    return {'cycle_rank_entries_audited':len(ranks),'cycle_complete_short_profiles_bound':112560,
            'cycle_witness_integer_maps_replayed':maps,'cycle_witness_addition_columns':columns}


def constructor_review(data):
    assert data['status'] == 'passed'
    checked = 0
    def walk(obj):
        nonlocal checked
        if isinstance(obj,dict):
            if {'expression','domain_lower','value_at_lower','strict'} <= obj.keys():
                a,c = obj['expression']; lower = obj['domain_lower']
                assert obj['value_at_lower'] == a*lower+c
                assert a >= 0 and a*lower+c >= int(obj['strict'])
                checked += 1
            for child in obj.values():
                walk(child)
        elif isinstance(obj,list):
            for child in obj:
                walk(child)
    walk(data['uniform_certificates'])
    assert data['uniform_certificates']['surviving_bits'] == [0,1,0]
    assert sum(row['all_preimages'] for row in data['complete_image_controls']) == 86757
    assert sum(row['hypothesis_matches'] for row in data['complete_image_controls']) == 34500
    assert len(data['bounded_raw_inverse_controls']) == 4
    assert len(data['frozen_compact_prefix_controls']) == 5
    for row in data['frozen_compact_prefix_controls']:
        assert row['first_three_pairs'][2]-row['image_bound'] == row['violation'] > 0
    assert data['all_splits_and_centers_of_constructor_prefix_excluded']
    return {'constructor_affine_half_line_bounds_audited':checked,'constructor_image_controls_bound':86757}


def vector(x):
    return (x,0,0,0) if isinstance(x,int) else tuple(x)


def add(*terms):
    return tuple(sum(v) for v in zip(*(vector(x) for x in terms)))


def scale(k,x):
    return tuple(k*v for v in vector(x))


def affine_edge(base,source,target,x,y):
    a,d,e,f,k = source
    A,D,E,F,K = target
    u = add(x,a,scale(-A,base))
    v = add(x,D,scale(-d,base))
    low = add(u,v,e,scale(-E,base))
    high = add(u,v,F,scale(-f,base))
    assert add(low,k) == vector(y) and high == vector(K)
    bounds = [vector(x),add(scale(2,base),-2,scale(-1,x))]
    bounds += [bound for digit in (u,v,low,high) for bound in (digit,add(base,-1,scale(-1,digit)))]
    assert all(all(c >= 0 for c in bound) for bound in bounds)


def ceiling_review(author, reviewer):
    assert author['status'] == reviewer['status'] == 'passed'
    cert = author['uniform_affine_certificate']
    counts = {'fixed_odd_rejections':2032,'raw_carry_choices':4064,
              'uniform_bound_rejections':1704,'uniform_legal_raw_edges':328}
    assert cert['counts'] == counts
    r = reviewer['affine_certificate_review']
    assert r['raw_branch_counts'] == counts and r['complete_transition_multisets_match']
    assert r['all_signs_proved_over_unbounded_orthants']
    assert cert['ambiguous_branch_count'] == cert['terminal_first_row_edges'] == 0
    assert len(cert['unique_sign_certificates']) == r['sign_certificate_count'] == 391
    for sign in cert['unique_sign_certificates']:
        xs = sign['coefficients']
        assert all(type(x) is int for x in xs) and len(xs) == 4
        assert all(x >= 0 for x in xs) if sign['nonnegative'] else xs[0] < 0 and all(x <= 0 for x in xs[1:])
    edges = 0
    for transient, rows in ((True,cert['transient_layers']),(False,cert['generic_phase_steps'])):
        for row in rows:
            if transient:
                i, m = row['boundary'], (77,0,0,8)
                def R(j):
                    return vector(1) if j == 0 else add(m,(2-5*2**(j-1)) if j%2 else (-2+5*2**(j-1)))
                output = add(R(i-1),R(i))
            else:
                m = row['affine_m']
                output = add(scale(2,m),scale(1 if row['index_residue']%2 else -1,row['affine_t']))
            base = add(scale(2,m),1)
            for edge in row['transitions']:
                q,z = edge['source']; Q,Z = edge['target']
                affine_edge(base,q,Q,edge['middle_pair'],output)
                affine_edge(base,z,Z,edge['outer_pair'],edge['middle_pair'])
                edges += 1
    assert edges == 160
    scope = author['theorem_scope']
    assert scope['all_second_predecessors_of_each_specified_prefix_excluded']
    assert scope['three_earliest_entry_variants_have_sharp_ancestry_ceiling_one']
    assert scope['arbitrary_other_jumps_or_intermediates_excluded'] is False
    assert scope['ordinary_lychrel_claim_asserted'] is False
    for row in author['bounded_raw_product_controls']:
        assert row['product_state_counts'][-1] == 0 and all(row['product_state_counts'][:-1])
        assert len(row['product_state_counts']) == row['first_empty_boundary'] == row['nu']
    for row in author['frozen_three_variant_controls']:
        assert row['ending_variants'] == 3
        assert row['minimum_two_map_source_width'] >= row['required_genuine_pair_width']
    return {'ceiling_complete_raw_carry_choices_bound':4064,'ceiling_affine_product_edges_rechecked':edges,
            'ceiling_unbounded_sign_certificates_rechecked':391}


def finite_head_review(data):
    assert data['status'] == 'base19_finite_head_exit_verified'
    assert data['graph_rebuilt_from_raw_two_addition_columns']
    assert data['all_terminal_raw_states_accept']
    assert data['producer_or_summary_api_imported'] is False
    cert = data['certificate']
    assert cert['initial_second_pairs'] == list(range(37))
    assert cert['stationary_prefix_excluded_from_radius_three'] == [16,23,9]
    assert cert['source_width_threshold_for_all_five_genuine_pairs'] == 10
    previous = {(16,x) for x in range(37)}
    expected_counts = [(37,39,10,5),(369,535,78,7),
                       (2886,4068,82,8),(3034,3114,0,7)]
    assert [row['radius'] for row in cert['layers']] == [2,3,4,5]
    for layer, counts in zip(cert['layers'],expected_counts):
        nodes,graph,core = audit_layer(layer)
        expected = previous if layer['radius'] == 2 else {
            w+(x,) for w in previous for x in range(37)
            if (w+(x,))[:3] != (16,23,9)}
        assert {tuple(w) for w in nodes} == expected
        assert tuple(layer[k] for k in ('vertex_count','edge_count',
            'survivor_count','strict_pruning_rounds')) == counts
        assert list(map(len,layer['removed_by_round'])) == layer['removal_layer_sizes']
        previous = {tuple(nodes[i]) for i in core}
    assert not previous
    rounds = [row['strict_pruning_rounds'] for row in cert['layers']]
    assert rounds == cert['lookahead_rounds'] == [5,7,8,7]
    assert sum(rounds) == cert['total_lookahead_maps'] == 27
    assert cert['maximum_head16_no_stationary_segment_edges'] == sum(rounds)-1
    assert data['minimum_actual_image_width_with_head16'] == 4
    assert data['head_exit_map_bound_at_width_at_least10'] == 27
    assert data['head_exit_map_bound_at_all_eligible_widths'] == 27+(10-4) == 33
    assert data['first_changed_head'] == 15
    assert data['infinite_orbit_Z_return_gap_bound_after_time_two'] == 1+33+3+1 == 38
    assert data['infinite_orbit_Z_return_gap_bound_after_width_at_least10'] == 1+27+3+1 == 32
    for key in ('actual_Q_image_premise_required_for_no_stationary_inheritance',
                'missing_stationary_prefix_is_forward_invariant_for_actual_images',
                'return_gap_requires_a_prior_actual_Z_visit'):
        assert data[key]
    for key in ('head_exit_bounds_claimed_optimal','return_gap_bounds_claimed_optimal',
                'finite_head_exit_claimed_to_terminate_Q',
                'universal_Q_termination_or_ordinary_Lychrel_existence_claimed'):
        assert data[key] is False

    def word_of(number,width):
        word = []
        for _ in range(width):
            number,digit = divmod(number,19)
            word.append(digit)
        assert number == 0
        return word

    small = data['small_width_controls']
    assert small['complete_width_one_source_profiles'] == 10
    assert small['complete_defined_width_two_source_profiles'] == 19
    for width,count,key in ((1,10,'width_two_image_heads'),
                            (2,19,'width_three_image_heads')):
        heads = []
        for source in range(count):
            word = integer_q(word_of(source,width))
            assert value(word) == (4*source+1 if width == 1 else 40*source+1)
            heads.append(word[0]+word[-1])
        assert heads == small[key] and all(head%2 for head in heads)
    assert small['width_three_source_profiles_checked'] == 361
    controls = small['actual_width_four_head16_images']
    assert len(controls) == 18
    assert max(row['exit_map'] for row in controls) == small['maximum_observed_width_four_exit_map'] == 7
    for row in controls:
        source = word_of(row['source_value'],row['source_width'])
        assert value(integer_q(source)) == row['states'][0]['value']
    saved = data['saved_actual_image_controls']
    assert [row['exit_map'] for row in saved] == [11,14,13,12]
    for row,witness in zip(saved,read(REPORTS[2])['actual_witnesses']):
        assert row['states'][0]['value'] == value(integer_q(witness['initial_digits_low_first']))
    maps = 0
    for row in controls+saved:
        states = row['states']
        assert len(states) == row['exit_map']+1
        assert row['exit_map'] <= row['proved_bound_for_initial_width'] == 27+max(0,10-states[0]['width'])
        previous_word = None
        for t,state in enumerate(states):
            word = word_of(state['value'],state['width'])
            profile = [word[j]+word[-1-j] for j in range(len(word)//2)]
            assert state['time'] == t and state['radial_profile'] == profile
            assert profile[:3] != [16,23,9]
            assert profile[0] == (15 if t == row['exit_map'] else 16)
            if previous_word is not None:
                assert word == integer_q(previous_word)
                maps += 1
            previous_word = word
    return {'finite_head_graph_vertices_audited':6326,
            'finite_head_graph_edges_audited':7756,
            'finite_head_lookahead_budget_checked':27,
            'finite_head_integer_control_maps_replayed':maps}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args = parser.parse_args()
    assert digest(BASELINE) == BASELINE_SHA and preserve(read(BASELINE)) == 2507
    prior = read(BASELINE)
    old = set(prior['inherited_non_overview_files_sha256']) | set(prior['new_files_sha256']) | OVERVIEWS | {BASELINE}
    expected,actual = old | ADDITIONS, inventory() | {MANIFEST}
    assert expected == actual, {'missing':sorted(expected-actual),'extra':sorted(actual-expected)}
    reports = [read(path) for path in REPORTS]
    for path,data in zip(REPORTS,reports):
        for source,sha in data['source_sha256'].items():
            assert digest(source) == sha, (path,source)
    review = stability_review(*reports[:2])
    review.update(cycle_review(reports[2]))
    review.update(constructor_review(reports[3]))
    review.update(ceiling_review(reports[4],reports[5]))
    review.update(finite_head_review(reports[6]))
    check_text((ADDITIONS-{MANIFEST}) | OVERVIEWS)
    subprocess.run(['git','diff','--check'],cwd=ROOT,check=True)
    result = {'status':'odd_kernel_ancestry_head_stability_verified',
        'baseline':BASELINE,'baseline_sha256':BASELINE_SHA,
        'preserved_non_overview_direct_bindings':2507,
        'paper':PAPER,'paper_sha256':digest(PAPER),
        'new_reports_sha256':{p:digest(p) for p in REPORTS},
        'inherited_non_overview_files_sha256':{p:digest(p) for p in sorted(old-OVERVIEWS)},
        'new_files_sha256':{p:digest(p) for p in sorted(ADDITIONS-{MANIFEST})},
        'overview_documents_sha256':{p:digest(p) for p in sorted(OVERVIEWS)},
        'new_files':sorted(ADDITIONS-{MANIFEST}), 'independent_integration_review':review,
        'scope':{'three_specified_compact_prefixes_have_exact_ancestry_ceiling_one':True,
            'uniform_two_row_exclusion_includes_all_carry_choices':True,
            'compact_prefix_short_center_boundary_closed':True,
            'arbitrary_other_critical_entries_excluded':False,
            'base19_eventual_persistent_head_forces_full_stationary_block':True,
            'base19_infinite_orbit_stationary_shell_normal_form':True,
            'base19_actual_image_head16_without_S_exits_within33_maps':True,
            'base19_stripped_infinite_center_eventual_Z_gaps_at_most32':True,
            'base19_specified_four_cycle_exact_maximum_three_full_traversals':True,
            'phase24_exact_optimum_number_of_maps_known':False,
            'actual_graph_path_attainment_assumed':False,
            'full_short_kernel_return_horizon_exclusion_proved':False,
            'finite_seed_infinite_Q_orbit_constructed':False,
            'arbitrary_Q_termination_proved':False,
            'new_ordinary_Lychrel_construction':False,
            'broader_research_goal_completed':False},
        'review_roles':{
            'compact_ancestry':'Theory author; root audits image inequality, orthant coverage, all-parameter induction, terminal contradiction and width guard; independent reviewer rebuilds complete affine branches without importing producer.',
            'persistent_head':'Root author; arithmetic independently rebuilds complete graphs and deletion layers from raw columns; theory independently audits infinite-tail induction and all-width temporal stripping.',
            'cycle_bound':'Experiments author checks all outputs with two engines; arithmetic and root inspect proof and independently replay actual finite witnesses; complete short-center scope is audited.',
            'finite_head_exit':'Root discovers the avoiding-prefix hierarchy; arithmetic produces raw-column certificate and quantitative proof; theory and root independently audit lookahead budgets, small widths and low-summary recurrence.'},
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
    print(json.dumps({'status':result['status'],'preserved_bindings':2507,
        'new_files_excluding_manifest':len(ADDITIONS)-1,'independent_review':review}))


if __name__ == '__main__':
    main()
