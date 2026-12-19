"""Verify an exact fourth-entry center gate and its restricted width-three image."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_single_critical_depth import integer_columns

BASELINE = 'results/valuation_three_uniform_checkpoint_verification.json'
BASELINE_SHA = '29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee'
NOTE = 'docs/odd-valuation-three-fourth-entry-center-filter.md'
SCRIPT = 'scripts/verify_odd_valuation_three_fourth_entry_center_filter.py'
REPORT = 'results/odd_valuation_three_fourth_entry_center_filter.json'
OLD_CERT = 'results/odd_higher_valuation_short_entry_certificate.json.gz'
OLD_REPORT = 'results/odd_higher_valuation_short_entry_validation.json'


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def preservation():
    assert digest(BASELINE) == BASELINE_SHA
    saved = json.loads((ROOT/BASELINE).read_text())
    assert preserve(saved) == 2300
    assert len(set(saved['inherited_non_overview_files_sha256']) |
               set(saved['new_files_sha256'])) == 2292


def add_digits(digits, base, carry):
    result = []
    for x,y in zip(digits,reversed(digits)):
        carry,z = divmod(x+y+carry,base)
        result.append(z)
    return result,carry


def literal_centers(m,a,e,f,z):
    base,d,p = 2*m+1,1-a,1-e+f
    first,out = add_digits([z],base,a)
    if out != d:
        return None
    second,out = add_digits(first,base,e)
    if out != f:
        return None
    middle = second+[p]
    first,out = add_digits(middle,base,0)
    if out:
        return None
    second,final = add_digits(first,base,1)
    return dict(P1_center=middle,T=sum(middle),residual_digits=second+[final])


def reduced_filter(m,a,e,f,z):
    u = 2*z+a-(2*m+1)*(1-a)
    if not (1 <= u <= 2*m-1 and u % 2 == 1):
        return None
    if f != int(u >= m) or u == m and e != 1:
        return None
    T = 2*u+1-2*m*f
    digits = [2*T+1,2*T,0] if T < m else [2*(T-m),2*(T-m),1]
    return dict(P1_center=[2*u+e-(2*m+1)*f,1-e+f],T=T,residual_digits=digits)


def affine_plus(x,y):
    return tuple(a+b for a,b in zip(x,y))


def affine_scale(x,c):
    return tuple(c*a for a in x)


def wedge_nonnegative(expr,lower,upper):
    # expr is alpha*t+beta*v+gamma; t>=1 and lower(t)<=v<=upper(t).
    alpha,beta,gamma = expr
    endpoint = lower if beta >= 0 else upper
    slope,constant = alpha+beta*endpoint[0],gamma+beta*endpoint[1]
    assert slope >= 0 and slope+constant >= 0,(expr,lower,upper)


def symbolic_centers():
    base,top = (16,0,3),(16,0,2)
    cases = []
    for a,e,f,F in product((0,1),repeat=4):
        if f == 0:
            lower,upper = ((0,0),(2,-1)) if F == 0 else ((2,0),(4,-1))
        else:
            lower,upper = ((4,0 if e else 1),(6,-1)) if F == 0 else ((6,0),(8,0))
        wedge_nonnegative((upper[0]-lower[0],0,upper[1]-lower[1]),lower,upper)
        z = (0,1,0) if a else (8,1,2)
        u = (0,2,1)
        low = (-16*f,4,2+e-3*f)
        p = (0,0,1-e+f)
        T = (-16*f,4,3-2*f)
        qlow = (-32*f-16*F,8,7-4*f-3*F)
        qhigh = (-32*f-16*F,8,6-4*f-2*F)
        for value in (z,u,low,p,T,qlow,qhigh):
            wedge_nonnegative(value,lower,upper)
            wedge_nonnegative(affine_plus(top,affine_scale(value,-1)),lower,upper)
        assert affine_plus(affine_scale(z,2),affine_plus((0,0,a),affine_scale(base,-(1-a)))) == u
        assert affine_plus(affine_scale(u,2),affine_plus((0,0,e),affine_scale(base,-f))) == low
        assert affine_plus(low,p) == T
        assert affine_plus(affine_scale(T,2),affine_plus((0,0,1),affine_scale(base,-F))) == qlow
        assert affine_plus(affine_scale(T,2),affine_plus((0,0,F),affine_scale(base,-F))) == qhigh
        cases.append(dict(a=a,e=e,f=f,final_high_carry=F,parameter_domain='t>=1',
            v_lower=lower,v_upper=upper,z=z,u=u,P1_center=[low,p],T=T,
            residual_low_high=[qlow,qhigh],residual_pending=F))
    return cases


def finite_controls():
    records = []
    for m in (9,17,25,1753):
        accepted,T_counts,total = 0,Counter(),0
        for a,e,f in product((0,1),repeat=3):
            for z in range(2*m+1):
                direct = literal_centers(m,a,e,f,z)
                reduced = reduced_filter(m,a,e,f,z)
                assert direct == reduced,(m,a,e,f,z,direct,reduced)
                total += 1
                if reduced is not None:
                    accepted += 1
                    T_counts[reduced['T']] += 1
                    value = sum(digit*(2*m+1)**j for j,digit in enumerate(reduced['residual_digits']))
                    assert value == 2*reduced['T']*(2*m+2)+1
                    first,overflow = add_digits([reduced['T'],0],2*m+1,0)
                    assert overflow == 0 and first == [reduced['T']]*2
                    second,overflow = add_digits(first,2*m+1,1)
                    assert second+[overflow] == reduced['residual_digits']
                    if reduced['T'] % 4 == 1:
                        z0 = (reduced['T']-1)//4
                        first,overflow = add_digits([z0],2*m+1,0)
                        assert overflow == 0
                        second,overflow = add_digits(first,2*m+1,1)
                        assert second+[overflow] == [reduced['T'],0]
        assert accepted == 4*m-2
        assert T_counts == Counter({T:2 if T == 1 else 4 for T in range(1,2*m,2)})
        records.append(dict(m=m,base=2*m+1,all_terminal_bit_digit_choices=total,
            accepted=accepted,distinct_residual_centers=len(T_counts),full_local_filter_equal=True))
    return records


def boundary_gate(base,source,target,inputs):
    if len(source) != 3 or len(target) != 3 or len(inputs) != 3:
        return None
    m = base//2
    output = m
    for before,after,x in zip(source,target,inputs):
        if (x,after) not in integer_columns(base,before,output):
            return None
        output = x
    outer_before,outer_after = source[2],target[2]
    a,d,e,f,_ = outer_before
    if outer_after[:4] != (d,a,f,e) or inputs[2] % 2:
        return None
    g,h,E,F,z = target[1]
    if g != h or E != F:
        return None
    a,d,e,f,p = target[0]
    if a+d != 1 or p != 1-e+f:
        return None
    result = reduced_filter(m,a,e,f,z)
    if result is not None:
        result = dict(result,short_source_middle_digit=inputs[2]//2)
    return result


def frozen_witness_control():
    report = json.loads((ROOT/OLD_REPORT).read_text())
    assert report['status'] == 'odd_higher_valuation_short_entry_independently_verified'
    assert report['certificate_sha256'] == digest(OLD_CERT)
    saved = json.loads(gzip.decompress((ROOT/OLD_CERT).read_bytes()))
    digits = saved['literal_witness']['literal_digits']
    center_rows = report['literal_witness']['center_rows']
    base,L,K = 3507,696,695
    terminal = [(0,1,0,0,826)]
    terminal += [tuple(row['first_carries']+row['second_carries']+[row['appended_pending_digit']])
                 for row in center_rows[:2]]
    source,target,inputs,local = [],[],[],[]
    for time in (2,1,0):
        word,following = digits[time],digits[time+1]
        width = len(word)
        x = word[K]+word[width-K-1]
        y = following[K]+following[width-K]
        p = following[width-K]
        candidates = [tuple(flags)+(p,) for flags in product((0,1),repeat=4)
                      if (x,terminal[time]) in integer_columns(base,tuple(flags)+(p,),y)]
        assert len(candidates) == 1
        source.append(candidates[0]);target.append(terminal[time]);inputs.append(x)
        local.append(dict(time=time,source=candidates[0],target=terminal[time],input=x,output=y))
    result = boundary_gate(base,source,target,inputs)
    assert result == dict(P1_center=[3486,1],T=3487,residual_digits=[3468,3468,1],
                         short_source_middle_digit=206)
    assert digits[-1][L:len(digits[-1])-L] == result['residual_digits']
    changed = list(target);changed[1] = (1,0,1,1,871)
    assert boundary_gate(base,source,changed,inputs) is None
    changed = list(target);changed[2] = (0,0,0,0,826)
    assert boundary_gate(base,source,changed,inputs) is None
    assert reduced_filter(9,1,0,1,4) is None
    assert literal_centers(9,1,0,1,4) is None
    assert reduced_filter(9,1,1,1,4)['T'] == 1
    return dict(base=base,frozen_full_path_reachability_imported=True,
        newly_verified_last_raw_columns=local,accepted_boundary=result,
        historical_full_product_or_literal_replay=False,
        rejected_controls=['unequal_empty_center_first_carries','nonreflected_outer_terminal',
                           'forbidden_e_zero_at_u_equals_m'])


def main():
    preservation()
    symbolic = symbolic_centers()
    controls = finite_controls()
    witness = frozen_witness_control()
    sources = (BASELINE,NOTE,SCRIPT,OLD_CERT,OLD_REPORT,
        'docs/odd-valuation-three-four-row-cutoff-review.md','docs/odd-interval-centers.md',
        'docs/odd-stationary-preimages.md','docs/odd-interval-pulses.md',
        'docs/odd-finite-entry.md','docs/odd-higher-valuation-short-entry-review.md',
        'scripts/validate_binary_guarded_returns.py','scripts/validate_odd_single_critical_depth.py')
    result = dict(status='valuation_three_fourth_entry_center_gate_and_residual_family_verified',
        baseline=BASELINE,baseline_sha256=BASELINE_SHA,
        preserved_non_overview_direct_bindings=2300,preserved_unique_non_overview_paths=2292,
        symbolic_scope='m=8*t+1, all integer t>=1; v is restricted by each exact affine wedge',
        symbolic_center_cases=symbolic,finite_literal_controls=controls,frozen_witness_control=witness,
        residual_family='q=2*T*(b+1)+1, retained width3; T odd, 1<=T<=2m-1',
        residual_explicit_width_two_predecessor='Q_b(T,2)=q_T; source digits [T,0]',
        residual_width_one_subfamily='For T=1 modulo4, Q_b((T-1)/4,1)=(T,2)',
        complete_local_center_filter_proved=True,complete_boundary_language_equivalence_written=True,
        full_root_reachability_of_each_local_T_asserted=False,
        minimum_initial_width_asserted=False,all_width_growth_bound_asserted=False,
        arbitrary_auxiliary_termination_asserted=False,ordinary_lychrel_existence_asserted=False,
        historical_producers_or_test_suites_rerun=False,proof_assistant_formalization_asserted=False,
        source_sha256={name:digest(name) for name in sources})
    preservation()
    (ROOT/REPORT).write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status=result['status'],symbolic_cases=len(symbolic),
        complete_literal_terminal_choices=sum(row['all_terminal_bit_digit_choices'] for row in controls),
        new_saved_witness_raw_columns=3)))


if __name__ == '__main__':
    main()
