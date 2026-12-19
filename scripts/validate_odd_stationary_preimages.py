"""Independent affine elimination and forward-column language reconstruction."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_critical_odd_growth import AuditLanguages
from scripts.validate_odd_noncritical_growth import plus, times, const, minus, digit, feasible, value

CHECKPOINT = 'results/closure_checkpoint_verification.json'
CHECKPOINT_SHA = '8df73a60e3c6976c4323b7decfb5fc1d8bd2edd2b246530556757fe3c26c1980'
BOUND_FILES = {CHECKPOINT, 'docs/odd-stationary-preimages.md',
    'lychrelf/odd_stationary_preimages.py', 'scripts/certify_odd_stationary_preimages.py',
    'scripts/validate_odd_stationary_preimages.py', 'tests/test_odd_stationary_preimages.py',
    'lychrelf/auxiliary_stationary_rays.py', 'lychrelf/critical_odd_growth.py',
    'lychrelf/odd_auxiliary_growth.py', 'lychrelf/odd_noncritical_growth.py',
    'scripts/validate_odd_noncritical_growth.py', 'scripts/validate_critical_odd_growth.py',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py',
    'docs/auxiliary-stationary-rays.md', 'docs/odd-auxiliary-growth.md'}


def ranges(c,d,k,m):
    lo = const(0) if (c,d)==(0,0) else const(2) if (c,d)==(1,0) else m
    hi = m if not d else plus(times(2,m),const(-2 if not c else 0))
    return [minus(k,lo),minus(hi,k)]


def raw_reference(key):
    parity,c,d,dd = key[:4]
    m,k = (2,0,parity),(0,1,0)
    b = plus(times(2,m),const(1))
    s = plus(times(1+d,b),times(-1,k),const(-1-dd))
    kk = plus(times(1+d,b),times(-2,k),const(-1+c-2*dd))
    r,rr = plus(k,const(d-c)),plus(kk,const(dd-d))
    return m,b,s,r,rr,[plus(m,const(-2))]+ranges(c,d,k,m)+ranges(d,dd,kk,m)


def confirm_witness(rows,witness):
    found = feasible(rows)
    assert (found is None) == (witness is None)
    if witness is not None:
        assert all(value(row,*witness)>=0 for row in rows)


def verify_symbolic(data):
    from itertools import product
    seen, count = [], 0
    for key in product((0,1),repeat=10):
        parity,c,d,dd,e,f,C,D,E,F = key
        m,b,s,r,rr,rows = raw_reference(key)
        p = plus(r,const(-e+f))
        rhs = plus(s,times(-1,p),const(-c-D-e),times(C+d+E,b))
        assert rhs[0]%2 == rhs[1]%2 == 0
        if rhs[2]%2:
            continue
        x = tuple(a//2 for a in rhs)
        u,v = plus(x,const(c),times(-C,b)),plus(x,const(D),times(-d,b))
        low,pending = plus(u,v,const(e),times(-E,b)),plus(u,v,const(F),times(-f,b))
        rows += digit(p,b)+[x,minus(plus(times(2,b),const(-2)),x)]
        for expression in (u,v,low,pending):
            rows += digit(expression,b)
        assert plus(low,p)==s
        errors = [minus(x,plus(s,times(f+d-1,m))),minus(plus(pending,const(E-F)),rr)]
        extras = [[]] if (C,D,E)!=(d,dd,f) else []
        extras += [[plus(times(sign,error),const(-1))] for error in errors for sign in (-1,1)]
        for extra in extras:
            assert feasible(rows+extra) is None
        count += len(extras)
        seen.append(list(key))
        saved = data['necessary_cases'][len(seen)-1]
        assert saved['id']==list(key)
        confirm_witness(rows,saved['witness'])
    assert len(data['necessary_cases'])==len(seen)
    seen=[]
    for key in product((0,1),repeat=7):
        parity,c,d,dd,e,f,F=key
        m,b,s,r,rr,rows=raw_reference(key)
        x=plus(s,times(f+d-1,m))
        p,pending,low=plus(r,const(-e+f)),plus(rr,const(-f+F)),plus(rr,const(e-f))
        u,v=plus(x,const(c),times(-d,b)),plus(x,const(dd),times(-d,b))
        assert plus(u,v,const(e),times(-f,b))==low
        assert plus(u,v,const(F),times(-f,b))==pending
        assert plus(low,p)==s
        rows += digit(p,b)+digit(pending,b)+digit(low,b)
        obligations=[x,minus(plus(times(2,b),const(-2)),x)]+digit(u,b)+digit(v,b)
        for bound in obligations:
            assert feasible(rows+[plus(times(-1,bound),const(-1))]) is None
        count+=len(obligations)
        seen.append(list(key))
        saved=data['sufficient_cases'][len(seen)-1]
        assert saved['id']==list(key)
        confirm_witness(rows,saved['witness'])
    assert len(data['sufficient_cases'])==len(seen)
    assert data['excluded_violation_systems']==count==3200
    assert data['parameter_scope']=='all integers m>=2; b=2m+1'
    assert data['finite_parameter_sampling_used_as_proof'] is False
    return {'necessary_cases':512,'sufficient_cases':128,'excluded_violation_systems':count}


def positive(base):
    modulus=2*base+7
    values=set()
    x=1
    while x not in values:
        values.add(x)
        x=x*2%modulus
    return 5 not in values and (-5)%modulus not in values


def verify_base(row):
    base,length=row['base'],row['pair_count']
    pattern,states=row['pattern'],row['reference_states']
    assert type(base) is int and base>=5 and base%2 and positive(base)
    assert length==len(pattern)==len(states) and len(set(map(tuple,states)))==length
    assert states[0]==[0,0,1,1,1]
    m=base//2
    critical={}
    for i,(state,s) in enumerate(zip(states,pattern)):
        c,d,e,f,k=state
        C,D,E,F,K=states[(i+1)%length]
        assert (e,f)==(1-c,1-d) and C==d
        assert all(value(v,0,k)>=0 for v in ranges(c,d,(0,1,0),(0,0,m)))
        u,v=s+c-base*C,s+D-base*d
        low,pending=u+v+e-base*E,u+v+F-base*f
        assert all(0<=digit_<base for digit_ in (u,v,low,pending))
        assert low+k==s and pending==K
        if u+v==base-1:
            assert c==d and k==m
            critical[i]=c
    assert row['critical_sites']==[[i,c] for i,c in critical.items()]
    assert len(critical)<=2
    assert all(1<=i<=length-3 for i in critical)
    assert all(abs(i-j)>=3 for i in critical for j in critical if i!=j)
    language=AuditLanguages(base)
    translated,lengths=language.import_nodes(row['nodes'])
    root=translated[row['root']]
    assert lengths[row['root']]==length
    actual=language.predecessor(language.singleton(pattern))
    assert root==actual
    assert language.predecessor(language.singleton(pattern),2*length-1)==0
    assert row['width_2L_minus_1_direct_S_preimage_empty'] is True
    pending=[(root,0,())]
    visited=set()
    while pending:
        node,i,history=pending.pop()
        if (node,i,history) in visited:
            continue
        visited.add((node,i,history))
        if i==length:
            assert node==1
            continue
        for symbol,child in language.table[node]:
            numerator=symbol-pattern[i]
            assert numerator%m==0
            bit=numerator//m-states[i][1]+1
            assert bit in (0,1)
            if i-1 in critical:
                a,middle=history
                assert not (critical[i-1]==0 and middle and not(a and bit))
                assert not (critical[i-1]==1 and not middle and (a or bit))
            pending.append((child,i+1,(history+(bit,))[-2:]))
    count=5**len(critical)*2**(length-3*len(critical))
    assert row['predecessor_word_count']==count==language.cardinality(root)
    assert row['all_final_states_are_merging_boundaries'] is True
    assert row['prefix_paths_asserted_to_have_finite_center_closure'] is False
    return {'base':base,'pair_count':length,'critical_sites':len(critical),
            'predecessor_words':count,'certificate_nodes':len(row['nodes'])}


def check_scope(data):
    assert data['schema']=='odd-stationary-preimages-v1'
    for key in ('one_step_language_theorem_all_positive_odd_bases','all_base_center_transport_two_branches'):
        assert data[key] is True
    assert data['one_step_count_formula']=='5^q * 2^(L-3q)'
    for key in ('all_critical_temporal_entry_delays_bounded_asserted',
                'all_critical_growth_cycles_excluded_asserted','all_Q_orbits_terminate_asserted',
                'ordinary_lychrel_existence_asserted'):
        assert data[key] is False


def validate(data,hashes=True):
    check_scope(data)
    assert data['checkpoint']==CHECKPOINT and data['checkpoint_sha256']==CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings']==1277
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest()==CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==1277
    if hashes:
        assert set(data['source_hashes'])==BOUND_FILES
        for name,digest in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest()==digest,name
    symbolic=verify_symbolic(data['symbolic'])
    rows=[verify_base(row) for row in data['finite_controls']]
    assert [row['base'] for row in rows]==[b for b in range(5,202,2) if positive(b)]+[767]
    return {'status':'odd_stationary_preimages_independently_verified',
            'checkpoint':CHECKPOINT,'checkpoint_sha256':CHECKPOINT_SHA,
            'preserved_non_overview_bindings':1277,'symbolic':symbolic,'finite_controls':rows,
            'control_bases':len(rows),'certificate_nodes':sum(row['certificate_nodes'] for row in rows),
            'one_step_language_theorem_all_positive_odd_bases':True,
            'all_critical_growth_cycles_excluded_asserted':False,
            'ordinary_lychrel_existence_asserted':False}


def main():
    path=ROOT/'results/odd_stationary_preimages_certificate.json.gz'
    report=validate(json.loads(gzip.decompress(path.read_bytes())))
    report['certificate']=str(path.relative_to(ROOT))
    report['certificate_sha256']=sha256(path.read_bytes()).hexdigest()
    destination=ROOT/'results/odd_stationary_preimages_validation.json'
    destination.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({key:report[key] for key in ('status','control_bases','certificate_nodes','symbolic')}))


if __name__=='__main__':
    main()
