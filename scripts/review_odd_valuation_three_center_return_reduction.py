"""Independent fixed-width arithmetic review of the conditional center graph."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/valuation_three_uniform_checkpoint_verification.json'
BASELINE_SHA = '29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee'
NOTE = 'docs/odd-valuation-three-center-return-reduction-review.md'
SCRIPT = 'scripts/review_odd_valuation_three_center_return_reduction.py'
REPORT = 'results/odd_valuation_three_center_return_reduction_review.json'
AUTHOR_NOTE = 'docs/odd-valuation-three-center-return-reduction.md'
AUTHOR_SCRIPT = 'scripts/verify_odd_valuation_three_center_return_reduction.py'
AUTHOR_REPORT = 'results/odd_valuation_three_center_return_reduction.json'


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def canonical(value):
    return sha256(json.dumps(value,separators=(',', ':')).encode()).hexdigest()


def preservation():
    assert digest(BASELINE) == BASELINE_SHA
    assert preserve(json.loads((ROOT/BASELINE).read_text())) == 2300


@lru_cache(None)
def direct_columns(base, source, output):
    # Solve for the input directly, independently of the author's sum/difference engine.
    a,d,e,f,p = source
    result = []
    for A,D,E,F in product((0,1),repeat=4):
        twice = output-p-a-D-e+base*(A+d+E)
        if twice % 2:
            continue
        x = twice//2
        u,v = x+a-base*A, x+D-base*d
        low,pending = u+v+e-base*E, u+v+F-base*f
        if 0 <= x <= 2*base-2 and all(0 <= digit < base for digit in (p,u,v,low,pending)):
            assert output == low+p
            result.append((x,(A,D,E,F,pending)))
    return tuple(result)


def modular_reference():
    base,m,N = 147,73,301
    ordinary = {}
    for k in range(m+1):
        ordinary[k+2*m+6] = (0,0,1,1,k)
        ordinary[k+1] = (1,0,0,1,k)
    for k in range(m,2*m+1):
        ordinary[k+2*m+8] = (0,1,1,0,k)
        ordinary[k+3] = (1,1,0,0,k)
    assert len(ordinary) == 4*(m+1)
    w, seen, states, symbols = 2*m+7, [], [], []
    while w not in seen:
        seen.append(w)
        source = ordinary[w]
        following = (-2*w)%N
        target = ordinary[following]
        c,d,_,_,k = source
        output = base*(1+d)-k-1-target[1]
        assert (output,target) in direct_columns(base,source,output)
        states.append(source)
        symbols.append(output)
        w = following
    assert w == seen[0] and len(seen) == 42
    assert not {m+2,3*m+7}.intersection(seen)
    assert [j for j,state in enumerate(states) if state[0] == state[1] and state[4] == m] == [9]
    signed, power = set(),1
    while power not in signed:
        signed.update((power,(-power)%N))
        power = 2*power%N
    assert 5 not in signed and len(signed) == 84
    return symbols,dict(modulus=N,root_orbit=seen,signed_power_count=len(signed),
                        critical_indices=[9],traps_absent=True)


def complete_raw_reconstruction(expected,S):
    P = S[:]
    P[8] -= 73
    P[9] -= 73
    roots = ((0,0,1,0,0),(0,0,1,1,1))
    frontier = set(product(roots,repeat=4))
    layers = []
    for boundary in range(len(S)+1):
        layers.append(dict(absolute_boundary=boundary,raw_stacks=len(frontier),
                           complete_layer_sha256=canonical(sorted(frontier))))
        if not frontier:
            break
        following = set()
        for stack in frontier:
            partial = [((),P[boundary])]
            for row in stack:
                partial = [(path+(target,),x) for path,y in partial
                           for x,target in direct_columns(147,row,y)]
            following.update(path for path,_ in partial)
        frontier = following
    assert layers == expected['complete_layers']
    assert layers[-1]['absolute_boundary'] == 17 and not frontier
    assert sum(layer['raw_stacks'] for layer in layers) == 8800
    corrupted = [dict(layer) for layer in layers]
    corrupted[5]['raw_stacks'] -= 1
    assert corrupted != expected['complete_layers']
    direct_columns.cache_clear()
    return dict(complete_layers=layers,compared_raw_stacks=8800,
                engine='independent direct-input numerator with all sixteen target bit choices')


def reverse_width(value,width,base):
    answer = 0
    for _ in range(width):
        value,digit = divmod(value,base)
        answer = base*answer+digit
    assert value == 0
    return answer


def exact_Q(value,width,base):
    first = value+reverse_width(value,width,base)
    if first >= base**width:
        return None
    return first+reverse_width(first,width,base)+1,width+1


def low_digits(value,width,base):
    ds = []
    for _ in range(width):
        value,digit = divmod(value,base)
        ds.append(digit)
    assert value == 0
    return ds


def reconstruct_graph(expected,S):
    records,edges,histogram = [],[],Counter()
    defined_digit_columns,all_digit_columns,defined_maps = 0,0,0
    for T in range(1,146,2):
        value,width = 296*T+1,3
        assert exact_Q(T,2,147) == (value,width)
        trace = [(value,width)]
        for step in range(1,85):
            following = exact_Q(value,width,147)
            all_digit_columns += width if following is None else 2*width
            if following is None:
                histogram[step] += 1
                records.append(dict(T=T,first_undefined_map=step,trace_sha256=canonical(trace)))
                break
            defined_digit_columns += 2*width
            defined_maps += 1
            value,width = following
            trace.append(following)
        else:
            ds = low_digits(value,width,147)
            radial = [ds[j]+ds[-j-1] for j in range(42)]
            residual = ds[42:-42]
            assert len(residual) == 3
            is_S = radial == S
            if is_S:
                U,remainder = divmod(sum(digit*147**i for i,digit in enumerate(residual))-1,296)
                assert remainder == 0 and U % 2 == 1 and 1 <= U < 146
                edges.append([T,U])
            records.append(dict(T=T,first_undefined_map=None,horizon_has_S=is_S,
                                residual_digits_low_first=residual,trace_sha256=canonical(trace)))
    assert records == expected['vertex_records']
    assert edges == expected['edges'] == []
    assert sum(histogram.values()) == expected['undefined_before_or_at_horizon'] == 25
    assert len(records)-sum(histogram.values()) == expected['survive_horizon'] == 48
    assert all_digit_columns == expected['literal_addition_digit_columns']
    assert defined_digit_columns == 417086
    assert {row['T'] for row in records} == set(range(1,146,2))
    altered = [dict(row) for row in records]
    altered[0]['trace_sha256'] = '0'*64
    assert altered != records
    return dict(vertices=73,horizon=84,edges=edges,longest_path_edges=0,
                first_undefined_map_histogram=sorted(histogram.items()),
                survive_horizon=48,compared_complete_trajectory_hashes=len(records),
                defined_maps=defined_maps,defined_addition_digit_columns=defined_digit_columns,
                all_attempted_addition_digit_columns=all_digit_columns,
                uniform_bound='depth <= 1+floor(n/80)',
                sharper_bound='depth>=2 implies n>=84+80*(depth-2)')


def failed_shortcut(expected):
    failures,capped = Counter(),[]
    for T in range(1,3506,2):
        value,width = 7016*T+1,3
        for step in range(1,129):
            following = exact_Q(value,width,3507)
            if following is None:
                failures[step] += 1
                break
            value,width = following
        else:
            capped.append(T)
    assert sorted(failures.items()) == [tuple(row) for row in expected['first_undefined_map_histogram']]
    assert len(capped) == expected['still_defined_count'] == 1689
    assert sum(failures.values()) == expected['undefined_count'] == 64
    assert canonical(capped) == expected['capped_parameters_sha256']
    return dict(complete_new_128_map_experiment_reconstructed=True,
                undefined_count=64,still_defined_count=1689,
                no_future_termination_inferred=True,historical_3507_product_replayed=False)


def main():
    preservation()
    saved = json.loads((ROOT/AUTHOR_REPORT).read_text())
    assert saved['status'] == 'conditional_center_graph_exact_controls_verified'
    for name,expected in saved['source_sha256'].items():
        assert digest(name) == expected,name
    S,modular = modular_reference()
    raw = complete_raw_reconstruction(saved['complete_base147_raw_P1_fourth_predecessor_control'],S)
    graph = reconstruct_graph(saved['complete_base147_center_graph'],S)
    shortcut = failed_shortcut(saved['failed_quick_termination_shortcut'])
    names = (BASELINE,NOTE,SCRIPT,AUTHOR_NOTE,AUTHOR_SCRIPT,AUTHOR_REPORT,
             'docs/odd-valuation-three-fourth-entry-center-filter-review.md',
             'results/odd_valuation_three_fourth_entry_center_filter_review.json',
             'docs/odd-valuation-three-local-windows.md',
             'docs/odd-valuation-three-local-memory-mathematical-review.md',
             'docs/odd-valuation-three-four-row-cutoff-review.md',
             'docs/odd-higher-valuation-short-entry-review.md',
             'docs/auxiliary-stationary-rays.md',
             'scripts/validate_binary_guarded_returns.py')
    result = dict(status='conditional_center_return_reduction_independently_reviewed',
                  preserved_direct_bindings=2300,base147_modular_reference=modular,
                  complete_raw_reconstruction=raw,complete_center_graph=graph,
                  failed_shortcut_reconstruction=shortcut,
                  theorem='Under explicit D4 hypotheses, a graph cycle exists iff some finite-seed Q orbit has unbounded S-depth.',
                  cycle_implication_and_all_width_bounds_mathematically_reviewed=True,
                  independent_endpoint_scout_agreement=True,
                  endpoint_scout_used_as_computational_input=False,
                  base224691_D4_hypotheses_assumed=False,
                  all_bases_graph_acyclicity_asserted=False,
                  arbitrary_Q_termination_asserted=False,
                  ordinary_lychrel_construction_asserted=False,
                  historical_producers_or_test_suites_rerun=False,
                  source_sha256={name:digest(name) for name in names})
    preservation()
    (ROOT/REPORT).write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status=result['status'],raw_stack_records=8800,
                          vertices=73,edges=0,base3507_capped=1689)))


if __name__ == '__main__':
    main()
