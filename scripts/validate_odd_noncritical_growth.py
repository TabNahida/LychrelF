"""Rebuild the uniform carry proof and eliminate integers in the other order.

No new producer arithmetic or symbolic elimination helper is imported.
The checker splits the k variable and eliminates h, reversing the
producer's elimination order. It also rebuilds concrete carry layers.
"""
from hashlib import sha256
from itertools import product
from math import lcm
import gzip
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
CHECKPOINT='results/transport_checkpoint_verification.json'
CHECKPOINT_SHA='26e9af7d4f08a2276aa75f7a023d6abef7d872e0b1493084646c12920d7d12d6'


def plus(*rows):return tuple(map(sum,zip(*rows)))
def times(n,row):return tuple(n*x for x in row)
def const(n):return (0,0,n)
def minus(a,b):return plus(a,times(-1,b))
def eq(a,b):
    difference=minus(a,b)
    return [difference,times(-1,difference)]
def digit(a,b):return [a,minus(plus(b,const(-1)),a)]
def value(row,h,k):return row[0]*h+row[1]*k+row[2]


def feasible(rows):
    """Exact integer elimination: split k by coefficients of h."""
    period=lcm(*(abs(a) for a,_,_ in rows if a))
    for residue in range(period):
        bounds_lo,bounds_hi,onevar=[],[],[]
        for a,b,c in rows:
            offset=b*residue+c
            if a>0:
                bounds_lo.append((-b*period//a,-(offset//a)))
            elif a<0:
                bounds_hi.append((b*period//(-a),offset//(-a)))
            else:onevar.append((b*period,offset))
        for lo in bounds_lo:
            for hi in bounds_hi:onevar.append((hi[0]-lo[0],hi[1]-lo[1]))
        smallest=largest=None
        invalid=False
        for coefficient,constant in onevar:
            if coefficient==0:
                if constant<0:invalid=True;break
            elif coefficient>0:
                bound=-(constant//coefficient)
                smallest=bound if smallest is None else max(smallest,bound)
            else:
                bound=constant//(-coefficient)
                largest=bound if largest is None else min(largest,bound)
        if invalid or (smallest is not None and largest is not None and smallest>largest):continue
        t=smallest if smallest is not None else min(0,largest) if largest is not None else 0
        lower=[a*t+c for a,c in bounds_lo];upper=[a*t+c for a,c in bounds_hi]
        h=max(lower) if lower else min(0,min(upper)) if upper else 0
        k=period*t+residue
        assert all(value(row,h,k)>=0 for row in rows)
        return h,k
    return None


def reference_bounds(c,d,p,m):
    if c==0 and d==0:low,high=const(1),plus(m,const(-1))
    elif c==0 and d==1:low,high=m,plus(times(2,m),const(-1))
    elif c==1 and d==0:low,high=const(1),m
    else:low,high=plus(m,const(1)),plus(times(2,m),const(-1))
    return [minus(p,low),minus(high,p)]


def exceptional_restrictions(c,d,p,m):
    if c==d:return eq(p,plus(m,const(2*c-1)))
    return []


def offset(c,d,m,b):return plus(times(1-2*d,m),const(2-2*c-2*d))


def rebuild_case(key):
    r,c,d,dd,changed,a,z,e,f,option,A,D,E,F=key
    if not changed and (a,z)!=(c,d):return None
    m,k=(2,0,r),(0,1,0);b=plus(times(2,m),const(1))
    s=plus(times(1+d,b),times(-1,k),const(-1-dd))
    # Obtain the reference target directly from its two first-sum digits.
    ref_low=plus(b,times(-1,k),const(-1+c-dd))
    ref_high=plus(b,times(-1,k),const(-1))
    kp=plus(ref_low,ref_high,const(1-dd),times(d-1,b))
    rho=plus(k,const(d-c))
    if changed:rho=plus(rho,offset(c,d,m,b))
    pending=plus(rho,const(f-e))
    output=plus(s,times(option*(2*d-1),m))
    numerator=plus(output,times(-1,pending),const(-a-D-e),times(A+z+E,b))
    assert numerator[0]%2==numerator[1]%2==0
    if numerator[2]%2:return None
    x=tuple(n//2 for n in numerator)
    first_low=plus(x,const(a),times(-A,b))
    first_high=plus(x,const(D),times(-z,b))
    out_low=plus(first_low,first_high,const(e),times(-E,b))
    out_pending=plus(first_low,first_high,const(F),times(-f,b))
    assert plus(out_low,pending)==output
    rows=[plus(m,const(-4))]+reference_bounds(c,d,k,m)+reference_bounds(d,dd,kp,m)
    if changed:rows+=exceptional_restrictions(c,d,k,m)
    rows+=digit(pending,b)+[x,minus(plus(times(2,b),const(-2)),x)]
    for expr in (first_low,first_high,out_low,out_pending):rows+=digit(expr,b)
    new_changed=bool(changed or option)
    expected=plus(kp,const(dd-d))
    if new_changed:expected=plus(expected,offset(d,dd,m,b))
    error=minus(plus(out_pending,const(E-F)),expected)
    forbidden=[]
    if not new_changed and (A,D)!=(d,dd):forbidden.append([])
    forbidden += [[plus(times(sign,error),const(-1))] for sign in (-1,1)]
    if new_changed:
        forbidden += [[plus(times(-1,term),const(-1))] for term in exceptional_restrictions(d,dd,kp,m)]
    input_failures=[]
    if not new_changed:
        for sa,sb in product((-1,1),repeat=2):
            input_failures.append([plus(times(sa,minus(x,s)),const(-1)),
                                   plus(times(sb,minus(x,plus(s,times(2*d-1,m)))),const(-1))])
    return rows,forbidden,input_failures


def check_symbolic(record):
    counts={'local_cases':0,'feasible_local_cases':0,'invariant_violations_checked':0,
            'preimage_symbol_violations_checked':0,'central_closure_cases':0}
    stored={tuple(row['id']):row['integer_witness'] for row in record['local_case_witnesses']}
    assert len(stored)==len(record['local_case_witnesses'])
    keys=set()
    for key in product((0,1),repeat=14):
        case=rebuild_case(key)
        if case is None:continue
        keys.add(key);counts['local_cases']+=1
        assert key in stored
        rows,forbidden,input_failures=case
        witness=feasible(rows)
        assert (witness is None)==(stored[key] is None),key
        counts['invariant_violations_checked']+=len(forbidden)
        counts['preimage_symbol_violations_checked']+=len(input_failures)
        if witness is None:continue
        assert all(value(row,*stored[key])>=0 for row in rows),key
        counts['feasible_local_cases']+=1
        for extra in forbidden+input_failures:
            assert feasible(rows+extra) is None,(key,extra,feasible(rows+extra))
    assert keys==set(stored)
    central=[]
    for parity,changed,c,d,e,f,option in product((0,1),repeat=7):
        if not changed and (c,d)!=(1,0):continue
        m,x=(2,0,parity),(0,1,0);b=plus(times(2,m),const(1))
        pending=plus(times(1+changed,m),const(-1-e+f))
        z=plus(times(2,x),const(c),times(-d,b))
        low=plus(times(2,z),const(e),times(-f,b))
        rows=[plus(m,const(-4))]
        for expr in (x,pending,z,low):rows+=digit(expr,b)
        rows+=eq(plus(low,pending),times(option,m))
        assert feasible(rows) is None,('central',parity,changed,c,d,e,f,option)
        central.append([parity,changed,c,d,e,f,option])
    counts['central_closure_cases']=len(central)
    assert set(map(tuple,central))==set(map(tuple,record['empty_central_cases']))
    assert len(central)==len(record['empty_central_cases'])
    assert record['counts']==counts
    assert record['parameter_scope']=='all integers m>=4; b=2m+1'
    assert record['finite_base_sampling_used_as_proof'] is False
    return counts


def inverse(base,q,y):
    a,d,e,f,p=q
    for A,D,E,F in product((0,1),repeat=4):
        numerator=y-p-e-a-D+base*(A+d+E)
        if numerator%2:continue
        x=numerator//2
        z=x+a-base*A;Z=x+D-base*d
        low=z+Z+e-base*E;pending=z+Z+F-base*f
        if 0<=x<=2*base-2 and all(0<=v<base for v in (z,Z,low,pending)):
            assert low+p==y
            yield x,(A,D,E,F,pending)


def concrete_controls(record):
    expected=[]
    for base in range(3,record['maximum_base']+1,2):
        m=base//2;N=2*base+7
        group=set();x=1
        while x not in group:
            group.update((x,(-x)%N));x=2*x%N
        if 5 in group or 3 in {5*x%N for x in group}:continue
        states={}
        for c,d in product((0,1),repeat=2):
            for k in range(m+1) if d==0 else range(m,2*m+1):
                e,f=1-c,1-d
                coordinate=(k+(base+3)*c+d-f-base-1)%N
                assert coordinate not in states
                states[coordinate]=(c,d,e,f,k)
        orbit=[];w=base+6
        while w not in orbit:
            orbit.append(w);w=-2*w%N
        assert w==orbit[0] and all(w in states for w in orbit)
        walk=[states[w] for w in orbit]
        layer={((0,0,1,0,0),False),((0,0,1,1,1),False)}
        count_states,count_edges=len(layer),0
        for i,ref in enumerate(walk):
            c,d,e,f,k=ref;following_ref=walk[(i+1)%len(walk)]
            symbol=base*(1+d)-k-1-following_ref[1]
            alternate=symbol+(2*d-1)*m
            next_layer=set()
            for q,changed in layer:
                for y in (symbol,alternate):
                    for _,target in inverse(base,q,y):
                        count_edges+=1
                        flag=changed or y!=symbol
                        a,z,E,F,p=target
                        C,D,_,_,K=following_ref
                        delta=m+2-2*C-(base+1)*D if flag else 0
                        assert p+E-F==K+D-C+delta
                        if flag:
                            assert (C,D)!=(0,0) or K==m-1
                            assert (C,D)!=(1,1) or K==m+1
                        else:assert (a,z)==(C,D)
                        next_layer.add((target,flag))
            layer=next_layer;count_states+=len(layer)
        assert layer and all(not flag for _,flag in layer)
        expected.append({'base':base,'period':len(walk),'image_layer_states':count_states,'image_layer_edges':count_edges})
    assert record=={'maximum_base':1001,'rows':expected,'bases':len(expected),
        'image_layer_states':sum(r['image_layer_states'] for r in expected),
        'image_layer_edges':sum(r['image_layer_edges'] for r in expected)}
    return {key:record[key] for key in ('bases','image_layer_states','image_layer_edges')}


def scope(data):
    assert data['schema']=='odd-noncritical-growth-v1'
    for key in ('all_noncritical_positive_odd_bases_growth_obstruction_proved',
                'all_bases_nine_modulo_ten_growth_obstruction_proved',
                'all_finite_widths_and_times_and_return_lengths'):assert data[key] is True
    for key in ('critical_bases_classified_by_this_growth_theorem',
                'all_Q_orbits_terminate_asserted','ordinary_lychrel_existence_asserted',
                'finite_base_sampling_used_as_proof'):assert data[key] is False


def validate(data,hashes=True):
    scope(data)
    assert data['checkpoint']==CHECKPOINT and data['checkpoint_sha256']==CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest()==CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==data['preserved_non_overview_bindings']==1212
    required={CHECKPOINT,'docs/odd-noncritical-growth.md','lychrelf/odd_noncritical_growth.py',
              'scripts/certify_odd_noncritical_growth.py','scripts/validate_odd_noncritical_growth.py',
              'tests/test_odd_noncritical_growth.py','lychrelf/odd_auxiliary_growth.py',
              'lychrelf/auxiliary_stationary_rays.py','scripts/validate_binary_guarded_returns.py',
              'scripts/validate_binary_flexible_returns.py'}
    assert set(data['source_hashes'])==required
    if hashes:
        for name,digest in data['source_hashes'].items():assert sha256((ROOT/name).read_bytes()).hexdigest()==digest,name
    symbolic=check_symbolic(data['symbolic_carry_invariant'])
    controls=concrete_controls(data['finite_controls'])
    return {'status':'odd_noncritical_growth_independently_verified',
            'checkpoint':CHECKPOINT,'checkpoint_sha256':CHECKPOINT_SHA,
            'preserved_non_overview_bindings':1212,'imports_producer_arithmetic':False,
            'independent_elimination_order':'split k and eliminate h; producer splits h and eliminates k',
            'symbolic_counts':symbolic,'finite_controls':controls,
            'all_noncritical_positive_odd_bases_growth_obstruction_proved':True,
            'ordinary_lychrel_existence_asserted':False,
            'finite_base_sampling_used_as_proof':False,
            'logical_reduction_to_stripping_is_written_proof':True}


def main():
    name='results/odd_noncritical_growth_certificate.json.gz'
    data=json.loads(gzip.decompress((ROOT/name).read_bytes()))
    result=validate(data)
    result.update(certificate=name,certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/odd_noncritical_growth_validation.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))


if __name__=='__main__':main()
