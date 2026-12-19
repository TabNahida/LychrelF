"""Verify fifth-entry local residuals and the mixed-width D5 return graph."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.review_odd_valuation_three_fourth_entry_center_filter import infeasible
from scripts.review_odd_valuation_three_center_return_reduction import exact_Q, low_digits

BASELINE = 'results/valuation_three_five_row_checkpoint_verification.json'
BASELINE_SHA = 'cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439'
NOTE = 'docs/odd-valuation-three-five-step-center-graph.md'
SCRIPT = 'scripts/verify_odd_valuation_three_five_step_center_graph.py'
REPORT = 'results/odd_valuation_three_five_step_center_graph.json'
OLD_GRAPH = 'results/odd_valuation_three_center_return_reduction_review.json'


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def canonical(value):
    return sha256(json.dumps(value,separators=(',', ':')).encode()).hexdigest()


def preservation():
    assert digest(BASELINE) == BASELINE_SHA
    saved = json.loads((ROOT/BASELINE).read_text())
    assert preserve(saved) == 2346
    assert len(set(saved['inherited_non_overview_files_sha256']) | set(saved['new_files_sha256'])) == 2331


def add(*values):
    return tuple(sum(entries) for entries in zip(*values))


def scale(value,factor):
    return tuple(factor*entry for entry in value)


def nonnegative(value,domain):
    assert infeasible(domain+[add(scale(value,-1),(0,0,-1))]),(value,domain)


def polynomial(affine):
    return {key:Fraction(value) for key,value in zip(((1,0),(0,1),(0,0)),affine) if value}


def padd(*values):
    result = Counter()
    for value in values:
        for monomial,coefficient in value.items():
            result[monomial] += coefficient
    return {key:value for key,value in result.items() if value}


def pmul(left,right):
    result = Counter()
    for (h,k),a in left.items():
        for (hh,kk),b in right.items():
            result[h+hh,k+kk] += a*b
    return {key:value for key,value in result.items() if value}


def represented_polynomial(digits,base):
    value,power = {},{(0,0):Fraction(1)}
    for digit in digits:
        value = padd(value,pmul(polynomial(digit),power))
        power = pmul(power,polynomial(base))
    return value


def symbolic_local_family():
    # m=2h+1, W=2k+1, h>=1, 0<=k<=2h-1.
    base,top,W = (4,0,3),(4,0,2),(0,2,1)
    base_domain = [(1,0,-1),(0,1,0),(2,-1,-1)]
    # delta, low carry, middle carry, final carry, additional domain constraints.
    cells = [
        (0,0,0,0,[(1,-1,-1),(1,-2,-1)]),
        (0,0,1,0,[(1,-1,-1),(-1,2,0)]),
        (0,1,1,1,[(1,-1,0),(-1,1,0)]),
        (1,1,0,1,[(-1,1,-1),(3,-2,0)]),
        (1,1,1,1,[(-1,1,-1),(-3,2,-1)]),
    ]
    cases,inequalities = [],0
    for (delta,C,J,F,extra),(a,e,f) in product(cells,product((0,1),repeat=3)):
        domain = base_domain+extra
        assert not infeasible(domain)
        r = (2*f,1,f)
        t = add(r,scale(base,1-a))
        first_pair = [add(r,(0,0,a)),add(r,(0,0,1-a))]
        p1_center = [add(W,(0,0,e-f)),W,(0,0,1-e+f)]
        H = add(W,(0,0,1))
        final_first = [H,add(scale(W,2),scale(base,-delta)),add(H,(0,0,delta))]
        A,B,D = final_first
        final_digits = [add(A,D,(0,0,1),scale(base,-C)),
                        add(scale(B,2),(0,0,C),scale(base,-J)),
                        add(A,D,(0,0,J),scale(base,-F)),(0,0,F)]
        assert add(t,(0,0,a),scale(base,-(1-a))) == first_pair[0]
        assert add(t,(0,0,1-a),scale(base,-(1-a))) == first_pair[1]
        assert add(*first_pair,(0,0,e),scale(base,-f)) == p1_center[0]
        assert add(*first_pair,(0,0,f),scale(base,-f)) == p1_center[1]
        assert add(p1_center[0],p1_center[2]) == H
        assert add(scale(p1_center[1],2),scale(base,-delta)) == final_first[1]
        nonnegative(t,domain)
        nonnegative(add(scale(top,2),scale(t,-1)),domain)
        inequalities += 2
        for digit in first_pair+p1_center+final_first+final_digits:
            nonnegative(digit,domain)
            nonnegative(add(top,scale(digit,-1)),domain)
            inequalities += 2
        value = represented_polynomial(final_digits,base)
        bplus = polynomial(add(base,(0,0,1)))
        expected = padd(pmul(polynomial(scale(W,2)),pmul(bplus,bplus)),
                        pmul(polynomial((0,0,2-delta)),pmul(polynomial(base),polynomial(base))),
                        polynomial((0,0,3+delta)))
        assert value == expected
        cases.append(dict(delta=delta,a=a,e=e,f=f,second_carries=[C,J,F],
                          domain_nonnegative=domain,source_sum=t,
                          P1_center=p1_center,residual_digits=final_digits))
    return dict(parameterization='m=2h+1, W=2k+1; h>=1, 0<=k<=2h-1',
                affine_cases=cases,proved_integer_inequalities=inequalities,
                residual_polynomial_identity_cases=len(cases))


def add_reversal(ds,base,carry):
    answer = []
    for x,y in zip(ds,reversed(ds)):
        carry,digit = divmod(x+y+carry,base)
        answer.append(digit)
    return answer,carry


def close_five_center(base,a,e,f,source):
    first,carry = add_reversal(source,base,a)
    if carry != 1-a:
        return None
    second,carry = add_reversal(first,base,e)
    if carry != f:
        return None
    P1 = second+[1-e+f]
    final_first,carry = add_reversal(P1,base,0)
    if carry:
        return None
    output,carry = add_reversal(final_first,base,1)
    return P1,output+[carry]


def residual_four(m,W):
    assert W % 2 == 1 and 1 <= W <= 2*m-3
    b = 2*m+1
    delta = int(W>m)
    return 2*W*(b+1)**2+(2-delta)*b*b+3+delta


def finite_center_controls():
    records = []
    for m in (3,5,7,9,17,33,73):
        base = 2*m+1
        counts,residuals = Counter(),{}
        for a,e,f in product((0,1),repeat=3):
            for x,y in product(range(base),repeat=2):
                actual = close_five_center(base,a,e,f,[x,y])
                t = x+y
                r = t-base*(1-a)
                W = 2*r+1-2*m*f
                accepted = 0 <= r <= 2*m-1 and f == int(r>=m) and 1 <= W <= 2*m-3
                assert (actual is not None) == accepted,(m,a,e,f,x,y)
                if actual is None:
                    continue
                P1,ds = actual
                assert P1 == [W+e-f,W,1-e+f]
                value = sum(d*base**j for j,d in enumerate(ds))
                assert value == residual_four(m,W)
                counts[W] += 1
                residuals[W] = value
        assert counts == Counter({W:4*base for W in range(1,2*m-2,2)})
        assert len(set(residuals.values())) == m-1
        # W=b-2 makes the final first sum overflow, although the preceding row closes.
        assert close_five_center(base,1,0,0,[m-1,0]) is None
        records.append(dict(m=m,base=base,all_bit_and_source_digit_choices=8*base*base,
                            accepted=4*base*(m-1),distinct_residuals=m-1))
    return records


def decode_vertex(value,width,m):
    base = 2*m+1
    if width == 3:
        T,remainder = divmod(value-1,2*(base+1))
        if not remainder and T % 2 == 1 and 1 <= T <= 2*m-1:
            return (3,T)
    elif width == 4:
        answers = []
        for delta in (0,1):
            W,remainder = divmod(value-(2-delta)*base*base-3-delta,2*(base+1)**2)
            if not remainder and W % 2 == 1 and 1 <= W <= 2*m-3 and delta == int(W>m):
                answers.append((4,W))
        assert len(answers) <= 1
        if answers:
            return answers[0]
    return None


def first_return(value,width,base,S):
    """Stop at the first S occurrence; a persistent later occurrence is not a second edge."""
    assert width in (3,4) and len(S)>=3
    m,L = base//2,len(S)
    trace = [(value,width)]
    earlier,later = 2*L+3-width,2*L+4-width
    for elapsed in range(1,later+1):
        following = exact_Q(value,width,base)
        if following is None:
            return dict(first_undefined_map=elapsed,trace_sha256=canonical(trace))
        value,width = following
        trace.append(following)
        if elapsed not in (earlier,later):
            continue
        digits = low_digits(value,width,base)
        if [digits[j]+digits[-j-1] for j in range(L)] != S:
            continue
        center = digits[L:-L]
        residual = sum(d*base**j for j,d in enumerate(center))
        target = decode_vertex(residual,len(center),m)
        assert target is not None, 'S at a permitted horizon must have a proved residual shape.'
        return dict(first_undefined_map=None,first_S_map=elapsed,target=target,
                    residual_digits=center,trace_sha256=canonical(trace))
    return dict(first_undefined_map=None,first_S_map=None,trace_sha256=canonical(trace))


def new_base147_four_width_control():
    saved = json.loads((ROOT/OLD_GRAPH).read_text())
    assert saved['status'] == 'conditional_center_return_reduction_independently_reviewed'
    assert saved['complete_center_graph']['vertices'] == 73
    assert saved['complete_center_graph']['edges'] == []
    orbit = saved['base147_modular_reference']['root_orbit']
    # Decode the saved short orbit; do not rerun the old root or width-three products.
    m,base,L = 73,147,42
    refs = []
    for w in orbit:
        if 1 <= w <= m+1:
            refs.append((1,0,w-1))
        elif m+3 <= w <= 2*m+3:
            refs.append((1,1,w-3))
        elif 2*m+6 <= w <= 3*m+6:
            refs.append((0,0,w-2*m-6))
        elif 3*m+8 <= w <= 4*m+8:
            refs.append((0,1,w-2*m-8))
        else:
            raise AssertionError(w)
    assert len(refs) == L
    S = [base*(1+d)-p-1-refs[(j+1)%L][1] for j,(_,d,p) in enumerate(refs)]
    vertices,edges,failed,survived = [],[],0,0
    for W in range(1,2*m-2,2):
        value = residual_four(m,W)
        assert decode_vertex(value,4,m) == (4,W)
        row = first_return(value,4,base,S)
        row = dict(W=W,**row)
        vertices.append(row)
        if row['first_undefined_map'] is not None:
            failed += 1
        elif row['first_S_map'] is not None:
            edges.append([(4,W),row['target']])
        else:
            survived += 1
    assert (len(vertices),failed,survived,edges) == (72,26,46,[])
    return dict(base=base,L=L,new_width_four_vertices=72,first_entry_horizons=[83,84],
                failures=failed,survive_both_horizons=survived,new_edges=edges,
                vertex_records=vertices,old_width_three_empty_graph_imported_from=OLD_GRAPH,
                old_width_three_trajectories_replayed=False,union_vertices=145,
                union_graph_edges=[],union_longest_path_edges=0)


def timing_controls():
    # Widths belong to the vertex identity. A repeated numerical label alone is not a cycle.
    same_label_vertices = [(3,1),(4,1)]
    assert len(set(same_label_vertices)) == 2
    records = []
    for L in (3,42,74154):
        for length in range(1,8):
            for widths in product((3,4),repeat=length+1):
                times = [2*L+right-left for left,right in zip(widths,widths[1:])]
                assert min(times)>0
                assert sum(times) == 2*L*length+widths[-1]-widths[0]
                if widths[0] == widths[-1]:
                    assert sum(times) == 2*L*length
        records.append(dict(L=L,three_to_four=2*L+1,four_to_three=2*L-1,
                            same_width=2*L,width_descent=2*L-5))
    return records


def main():
    preservation()
    symbolic = symbolic_local_family()
    finite = finite_center_controls()
    control = new_base147_four_width_control()
    timing = timing_controls()
    sources = (BASELINE,NOTE,SCRIPT,OLD_GRAPH,
               'scripts/review_odd_valuation_three_fourth_entry_center_filter.py',
               'scripts/review_odd_valuation_three_center_return_reduction.py',
               'docs/odd-valuation-three-exceptional-depth.md',
               'docs/odd-valuation-three-exceptional-depth-review.md',
               'results/odd_valuation_three_exceptional_depth_validation.json',
               'docs/odd-valuation-three-exceptional-fourth-entry.md',
               'docs/odd-valuation-three-exceptional-horizon-five-centers.md',
               'docs/odd-valuation-three-local-windows.md',
               'docs/odd-interval-centers.md',
               'docs/odd-valuation-three-fourth-entry-center-filter-review.md',
               'docs/odd-valuation-three-center-return-reduction-review.md',
               'docs/auxiliary-stationary-rays.md',
               'scripts/validate_binary_guarded_returns.py')
    result = dict(status='D5_local_residual_family_and_mixed_width_return_reduction_verified',
                  baseline_sha256=BASELINE_SHA,preserved_direct_bindings=2346,
                  preserved_distinct_non_overview_paths=2331,
                  local_arithmetic_scope='all odd m>=3; no full-root reachability claim',
                  symbolic_local_family=symbolic,finite_literal_controls=finite,
                  new_base147_width_four_control=control,timing_controls=timing,
                  base224691_parameters=dict(m=112345,L=74154,
                      local_width_three_vertices=112345,local_width_four_vertices=112344,
                      union_vertices=224689,three_to_four_horizon=148309,
                      four_to_three_horizon=148307,same_width_horizon=148308,
                      width_descent=148303),
                  complete_base224691_graph_evaluated=False,
                  complete_local_fifth_entry_gate_claimed=False,
                  globally_reachable_local_tuple_claimed=False,
                  unconditional_graph_acyclicity_claimed=False,
                  arbitrary_Q_termination_claimed=False,
                  ordinary_lychrel_construction_claimed=False,
                  historical_producers_or_large_products_replayed=False,
                  source_sha256={name:digest(name) for name in sources})
    preservation()
    (ROOT/REPORT).write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status=result['status'],affine_cases=len(symbolic['affine_cases']),
                          local_inequalities=symbolic['proved_integer_inequalities'],
                          new_width_four_vertices=72,new_edges=0)))


if __name__ == '__main__':
    main()
