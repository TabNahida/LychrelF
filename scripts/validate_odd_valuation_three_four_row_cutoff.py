"""Independently rebuild the unbounded four-row cutoff and audit its scope."""
from functools import lru_cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import copy
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_single_critical_depth import (
    raw_columns, plus, minus, times, intersect, union_intervals)

BASELINE = 'results/valuation_three_selective_checkpoint_verification.json'
BASELINE_SHA = 'cfaaf0cdcba8379a0cb61c042daca461ca140caa9c01930fa8e00b751b83a94f'
CERTIFICATE = 'results/odd_valuation_three_four_row_cutoff_certificate.json.gz'
NOTE = 'docs/odd-valuation-three-four-row-cutoff-review.md'
SCRIPT = 'scripts/validate_odd_valuation_three_four_row_cutoff.py'
REPORT = 'results/odd_valuation_three_four_row_cutoff_validation.json'
DOMAIN = (3072, None)
COUNTS = [32,256,800,192,448,288,288,512,928,1568,352,224,
          288,320,64,64,128,256,64,64,128,192,0]


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def preservation():
    assert digest(BASELINE) == BASELINE_SHA
    saved = json.loads((ROOT/BASELINE).read_text())
    assert preserve(saved) == 2281
    assert len(set(saved['inherited_non_overview_files_sha256']) |
               set(saved['new_files_sha256'])) == 2273


def canonical(value):
    return json.loads(json.dumps(value))


@lru_cache(None)
def columns(base, state, output, domain):
    return tuple(raw_columns(base, state, output, domain))


def reference(residue):
    m, base = (256, residue), (512, 2*residue+1)
    pairs = [(0,0),(0,1),(1,0),(0,0),(0,0)]
    pairs += [(0,1) if j % 2 == 0 else (1,0) for j in range(2,20)]
    pending = (32, (residue-9)//8)
    states = [(0,0,1,1,pending)]
    refs = [pending]
    # Reconstruct from the stationary recurrence, not the producer's closed form.
    ranges = {(0,0): ((0,0), m),
              (0,1): (m, plus(times(m,2),(0,-2))),
              (1,0): ((0,2), m)}
    for (c,d),(A,D) in zip(pairs,pairs[1:]):
        assert A == d
        pending = plus(minus(times(base,1+d),times(pending,2)),(0,-1+c-2*D))
        lo,hi = ranges[A,D]
        assert intersect(DOMAIN,[minus(pending,lo),minus(hi,pending)]) == DOMAIN
        states.append((A,D,1-A,1-D,pending))
        refs.append(plus(pending,(0,D-A)))
    for state in states:
        c,d,_,_,pending = state
        if (c,d) == (0,0):
            assert intersect(DOMAIN,[minus(pending,(0,2))]) == DOMAIN or pending == (0,0)
        # The complemented root would be D(k=2m-1), also absent.
        assert (c,d) != (1,1)
    for state,target,r,next_r in zip(states,states[1:],refs,refs[1:]):
        output = plus(r,next_r)
        matches = [(x,allowed) for x,nxt,allowed in columns(base,state,output,DOMAIN)
                   if x == output and nxt == target]
        assert matches == [(output,DOMAIN)]
    assert len(refs) == 23
    return m,base,refs


def normalized(row):
    a,d,e,f,p = row
    return a,d,e,plus(p,(0,e-f))


def terminal_gap(layer, residue, m, base, output):
    first = (0,0,1,plus(times(m,2),(0,-196606)))
    second = (0,1,1,(384,(3*residue-393179)//2))
    minimum_pending = (384,(3*residue-393181)//2)
    emitted, normalized_stacks = set(), set()
    for stack,domains in layer.items():
        assert domains == [DOMAIN]
        assert normalized(stack[0]) == first and normalized(stack[1]) == second
        normalized_stacks.add(tuple(normalized(row) for row in stack))
        assert intersect(DOMAIN,[minus(stack[1][4],minimum_pending)]) == DOMAIN
        for x,_,allowed in columns(base,stack[0],output,DOMAIN):
            assert allowed == DOMAIN
            emitted.add(x)
            assert not columns(base,stack[1],x,DOMAIN)
    assert emitted == {(0,196607),plus(m,(0,196607))}
    gap = minus(minimum_pending,plus(m,(0,196607)))
    assert gap == (128,(residue-786395)//2)
    assert intersect(DOMAIN,[minus(gap,(0,19))]) == DOMAIN
    assert len(layer) == 192 and len(normalized_stacks) == 12
    return dict(residue=residue, raw_terminal_stacks=len(layer),
        normalized_terminal_stacks=len(normalized_stacks), first_row_normalized=first,
        second_row_normalized=second, first_row_emitted_symbols=sorted(emitted),
        second_row_minimum_pending=minimum_pending, strict_pending_gap=gap,
        minimum_gap_at_parameter_lower_endpoint=gap[0]*DOMAIN[0]+gap[1],
        formula='pending_2 - input_1 >= (m-786395)/2 >= 19')


def reconstruct_case(residue):
    m,base,refs = reference(residue)
    graph = {}
    for flags in product((0,1),repeat=5):
        rows = []
        for row in range(4):
            e = flags[-1] if row == 3 else 1
            f = flags[row]
            rows.append((0,0,e,f,plus(refs[0],(0,f-e))))
        graph[tuple(rows)] = [DOMAIN]
    layers,outputs = [graph],[]
    for index,phase in enumerate(range(-3,19)):
        y = plus(plus(refs[index],refs[index+1]),times(m,-int(phase==0)-int(phase+1==0)))
        outputs.append(y)
        following = {}
        for stack,domains in graph.items():
            for domain in domains:
                partial = [((),y,domain)]
                for source in stack:
                    partial = [(path+(target,),x,allowed)
                               for path,output,interval in partial
                               for x,target,allowed in columns(base,source,output,interval)]
                for target,_,allowed in partial:
                    following.setdefault(target,[]).append(allowed)
        graph = {stack:union_intervals(domains) for stack,domains in following.items()}
        layers.append(graph)
    counts = [sum(map(len,layer.values())) for layer in layers]
    assert counts == COUNTS
    gap = terminal_gap(layers[-2],residue,m,base,outputs[-1])
    expected = dict(residue=residue,m=m,base=base,parameter_domain=DOMAIN,
        references=refs,outputs=outputs,first_empty_relative_boundary=19,
        state_domain_counts=counts,
        layers=[[dict(stack=stack,domains=domains) for stack,domains in sorted(layer.items())]
                for layer in layers])
    return canonical(expected),gap


def shape(data):
    assert data['schema'] == 'odd-valuation-three-four-row-cutoff-v1'
    assert data['status'] == 'complete_unbounded_four_row_products_empty_at_relative_boundary19'
    assert data['baseline'] == BASELINE and data['baseline_sha256'] == BASELINE_SHA
    assert data['preserved_non_overview_direct_bindings'] == 2281
    assert data['parameter_scope'] == 'm=256*u+r, r=1,9,...,249, all integers u>=3072'
    assert data['equivalent_m_scope'] == 'm>=786433 and m=1 modulo8'
    assert data['root_theorem_scope'] == ('Stationary-positive odd b=2m+1 with exactly one critical site '
                                       'and v2(b+5)=3.')
    assert data['unrestricted_P1_fourth_predecessor_empty'] is True
    assert data['unrestricted_five_edge_chain_penultimate_S'] is True
    assert data['conditional_first_entry_bound_from_width_at_least_2L'] == 4
    for key in ('minimum_initial_width_asserted','all_width_growth_bound_asserted',
                'arbitrary_auxiliary_termination_asserted','new_ordinary_lychrel_construction_asserted',
                'all_reset_stacks_claimed_root_reachable','separate_mathematical_review_asserted_by_producer'):
        assert data[key] is False
    assert [case['residue'] for case in data['cases']] == list(range(1,256,8))
    assert data['summary'] == dict(unbounded_residue_cases=32,inverse_rows=4,
        columns_per_case=22,layers_per_case=23,state_domain_records=238592)


def mutations(data,first_expected):
    rejected = []
    for name,alter in (
        ('missing_residue',lambda d:d['cases'].pop()),
        ('unsupported_all_width_theorem',lambda d:d.__setitem__('all_width_growth_bound_asserted',True)),
        ('incorrect_entry_horizon',lambda d:d.__setitem__('conditional_first_entry_bound_from_width_at_least_2L',5)),
    ):
        changed = dict(data)
        changed['cases'] = list(data['cases'])
        alter(changed)
        try:
            shape(changed)
        except AssertionError:
            rejected.append(name)
        else:
            raise AssertionError('mutation accepted: '+name)
    for name,alter in (
        ('finite_parameter_cap',lambda c:c['parameter_domain'].__setitem__(1,10**9)),
        ('omitted_reachable_stack',lambda c:c['layers'][10].pop()),
        ('changed_pending_digit',lambda c:c['layers'][10][0]['stack'][0][4].__setitem__(1,0)),
        ('changed_reference_branch',lambda c:c['references'][4].__setitem__(1,2)),
    ):
        changed = copy.deepcopy(first_expected)
        alter(changed)
        try:
            assert changed == first_expected
        except AssertionError:
            rejected.append(name)
        else:
            raise AssertionError('mutation accepted: '+name)
    return rejected


def main():
    preservation()
    saved = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    shape(saved)
    for name,expected in saved['source_sha256'].items():
        assert digest(name) == expected,name
    summaries,gaps,first_expected = [],[],None
    for record in saved['cases']:
        expected,gap = reconstruct_case(record['residue'])
        assert record == expected,record['residue']
        if first_expected is None:
            first_expected = expected
        summaries.append(dict(residue=record['residue'],state_domain_counts=record['state_domain_counts'],
            all_complete_layers_independently_equal=True,stationary_reference_columns_verified=22,
            first_empty_relative_boundary=19))
        gaps.append(gap)
        columns.cache_clear()
    rejected = mutations(saved,first_expected)
    sources = (BASELINE,CERTIFICATE,NOTE,SCRIPT,'docs/odd-valuation-three-four-row-cutoff.md',
        'scripts/certify_odd_valuation_three_four_row_cutoff.py',
        'scripts/validate_odd_single_critical_depth.py','scripts/validate_binary_guarded_returns.py',
        'docs/odd-valuation-three-local-windows.md','docs/odd-noncritical-growth.md',
        'docs/odd-interval-pulses.md','docs/odd-interval-centers.md',
        'docs/odd-higher-valuation-short-entry-review.md','docs/auxiliary-stationary-rays.md')
    result = dict(status='valuation_three_four_row_cutoff_independently_verified',blocking_findings=[],
        certificate=CERTIFICATE,certificate_sha256=digest(CERTIFICATE),
        baseline=BASELINE,baseline_sha256=BASELINE_SHA,
        preserved_non_overview_direct_bindings=2281,preserved_unique_non_overview_paths=2273,
        complete_affine_residue_cases=32,compared_complete_layers=736,
        compared_state_domain_records=238592,spatial_product_columns=704,
        stationary_reference_raw_columns=704,maximum_raw_frontier=1568,
        same_complete_layer_counts_all_residues=COUNTS,
        per_residue_cases=summaries,terminal_pending_gaps=gaps,
        terminal_minimum_pending_gap_over_all_parameters=19,
        separate_equation_reconstruction=True,new_producer_imported=False,
        mathematical_scope_review='Single-critical root theorem, first entry at most four from widths >=2L, no recovery.',
        width_2L_minus_1_possible_first_entry_horizons=[4],
        width_2L_minus_1_penultimate_word_if_entry='P1',
        exact_minimum_initial_width_asserted=False,all_width_growth_bound_asserted=False,
        arbitrary_auxiliary_termination_asserted=False,ordinary_lychrel_construction_asserted=False,
        proof_assistant_formalization_asserted=False,historical_full_products_or_test_suites_rerun=False,
        mutation_controls_rejected=rejected,source_sha256={name:digest(name) for name in sources})
    preservation()
    (ROOT/REPORT).write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status=result['status'],residue_cases=32,complete_layers=736,
        state_domain_records=238592,terminal_minimum_gap=19,mutation_controls=len(rejected))))


if __name__ == '__main__':
    main()
