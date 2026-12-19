"""Independent integer-affine and modular checks for stationary-ray classification."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import gcd
import gzip
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from scripts.validate_stationary_base_family import combination
from scripts.validate_stationary_plateau_buffers import check_fixed, check_buffer, independent_edges, plateau, prefix
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT='results/radial_checkpoint_verification.json'
CHECKPOINT_SHA='1363f8e2cb4f50c86231f18a652fef903e4bab55baff5f2fb8620a7505d7903c'
Z=(0,0,0)
O=(0,0,1)
KINDS=('A','B','C','D','E','G')
FLAGS={'A':(0,0,1,1),'B':(0,1,1,0),'C':(1,0,0,1),'D':(1,1,0,0),
       'E':(0,0,1,0),'G':(1,1,0,1),'R':(1,0,0,0),'T':(0,1,1,1)}
BOUND_FILES={
    'docs/stationary-arithmetic-classification.md','lychrelf/stationary_arithmetic_classification.py',
    'scripts/certify_stationary_arithmetic_classification.py',
    'scripts/validate_stationary_arithmetic_classification.py','tests/test_stationary_arithmetic_classification.py',
    'lychrelf/stationary_base_family.py','lychrelf/stationary_plateau_buffers.py',
    'lychrelf/binary_overflow_schedule.py','scripts/validate_stationary_base_family.py',
    'scripts/validate_stationary_plateau_buffers.py','scripts/validate_binary_flexible_returns.py',
    'scripts/validate_binary_guarded_returns.py','docs/stationary-base-family.md',
    'docs/stationary-plateau-buffers.md','docs/one-digit-plateaus.md',CHECKPOINT}


def A(*terms):
    return tuple(sum(t[i] for t in terms) for i in range(3))


def M(factor,term):
    return tuple(factor*x for x in term)


def D(left,right):
    return A(left,M(-1,right))


def C(value):
    return (0,0,value)


def norm(value):
    return json.loads(json.dumps(value))


def tighten(value):
    divisor=gcd(abs(value[0]),abs(value[1]))
    return (value[0]//divisor,value[1]//divisor,value[2]//divisor) if divisor else value


def source_bounds(parity,flags):
    c,d,f=flags
    base=(2,0,parity)
    if d==0 and f==1:
        return Z,(1,0,parity-1)
    if d==1 and f==0:
        return (1,0,0),D(base,O)
    if (c,d,f)==(0,0,0):
        return (1,0,parity-1),(1,0,parity-1)
    if (c,d,f)==(1,1,1):
        return (1,0,0),(1,0,0)
    if (c,d,f)==(1,0,0):
        return Z,Z
    return D(base,O),D(base,O)


def substitute_pending(term,pending):
    """Replace the formal pending variable by a fixed affine function of m."""
    assert pending[1]==0
    return A((term[0],0,term[2]),M(term[1],pending))


def verify_live(cells):
    expected=[(p,list(bits)) for p in (0,1) for bits in product((0,1),repeat=6)]
    assert [(cell['parity'],cell['bits']) for cell in cells]==expected
    feasible=dead=checks=0
    for cell in cells:
        p=cell['parity'];base=(2,0,p);minimum=2 if p==0 else 1
        c,d,f,cc,dd,ff=cell['bits'];k=(0,1,0)
        symbol=A(M(1+d,base),M(-1,k),C(-1-dd))
        u=A(symbol,C(c),M(-cc,base));v=A(symbol,C(dd),M(-d,base))
        total=A(u,v)
        a=A(total,C(1-c),M(-(1-cc),base))
        high=A(total,C(ff),M(-f,base))
        constraints=[(1,0,-minimum)]
        for digit in (k,u,v,a,high):
            constraints.extend([tighten(digit),tighten(D(D(base,O),digit))])
        assert cell['constraints']==norm(constraints)
        assert D(A(a,k),symbol)==Z
        if 'infeasible' in cell:
            combination(constraints,C(-1),cell['infeasible']);dead+=1;checks+=1
            continue
        lower,upper=source_bounds(p,(c,d,f))
        goals={'source_lower':D(k,lower),'source_upper':D(upper,k)}
        if cc!=d:
            goals['critical_upper']=D(D(base,O),symbol)
            goals['critical_lower']=D(symbol,D(base,O))
            # Every carry-changing branch is one of the two endpoint self-loops
            # or a dead-next root/transient branch; no other branch is hidden.
            assert (c,d,cc,dd,ff) in ((1,0,1,0,f),(0,1,0,1,f))
        assert cell['input']==list(symbol) and cell['target_pending']==list(high)
        assert cell['goals']==norm(goals) and set(cell['proofs'])==set(goals)
        for name,goal in goals.items():
            combination(constraints,goal,cell['proofs'][name]);checks+=1
        if (c,d,f) in ((0,0,0),(1,1,1),(1,0,0),(0,1,1)):
            assert lower==upper
            expected_bits={
                (0,0,0):(0,1-p,0),(1,1,1):(1,p,1),
                (1,0,0):(1,0,0),(0,1,1):(0,1,1)}[c,d,f]
            assert (cc,dd,ff)==expected_bits
            target_pending=D(base,O) if (c,d,f) in ((0,0,0),(1,0,0)) else Z
            assert substitute_pending(high,lower)==target_pending
        feasible+=1
    assert (len(cells),feasible,dead)==(128,44,84)
    return {'complete_inward_bit_cells':len(cells),'feasible_cells':feasible,
            'infeasible_cells':dead,'rational_witnesses_checked':checks}


def append_cuts(constraints,cuts):
    result=list(constraints)
    for cut in cuts:
        parents,weights=cut['parents'],cut['weights']
        assert len(parents)==len(weights)==2
        assert all(type(i) is int and 0<=i<len(result) for i in parents)
        assert all(type(w) is int and w>0 for w in weights)
        value=tighten(A(*(M(w,result[i]) for i,w in zip(parents,weights))))
        assert cut['result']==list(value)
        result.append(value)
    return result


def even_target(kind,coordinate):
    pending={'A':D(coordinate,(2,0,5)),'B':D(coordinate,(2,0,7)),
             'C':D(coordinate,O),'D':D(coordinate,C(3)),
             'E':(1,0,-1),'G':(1,0,0)}[kind]
    return tuple(C(bit) for bit in FLAGS[kind])+(pending,)


def verify_even(cells):
    assert [(c['source'],c['target']) for c in cells]==[(a,b) for a in KINDS[:4] for b in KINDS]
    base=(2,0,0);pending=(0,1,0);live=dead=cuts_checked=checks=0
    for cell in cells:
        source,target=cell['source'],cell['target']
        q=tuple(C(bit) for bit in FLAGS[source])+(pending,)
        domain=([(1,0,-2),(0,1,0),(1,-1,-1)] if source in ('A','C') else
                [(1,0,-2),(-1,1,0),(2,-1,-1)])
        coordinate={'A':(4,-2,4),'B':(4,-2,0),'C':(4,-2,5),'D':(4,-2,1)}[source]
        ranges={'A':((2,0,5),(3,0,4)),'B':((3,0,7),(4,0,6)),
                'C':(O,(1,0,0)),'D':((1,0,3),(2,0,2)),
                'E':((3,0,5),(3,0,5)),'G':((1,0,2),(1,0,2))}
        lower,upper=ranges[target]
        initial=domain+[tighten(D(coordinate,lower)),tighten(D(upper,coordinate))]
        assert cell['constraints']==norm(initial)
        constraints=append_cuts(initial,cell['integer_cuts']);cuts_checked+=len(cell['integer_cuts'])
        if 'infeasible' in cell:
            combination(constraints,C(-1),cell['infeasible']);dead+=1;checks+=1
            continue
        z=even_target(target,coordinate)
        c,d,e,f,k=q;cc,dd,ee,ff,kk=z
        symbol=A(M(1+d[2],base),M(-1,k),C(-1),M(-1,dd))
        u=A(symbol,c,M(-cc[2],base));v=A(symbol,dd,M(-d[2],base))
        total=A(u,v);a=A(total,e,M(-ee[2],base));high=A(total,ff,M(-f[2],base))
        identities={'stationary':D(A(a,k),symbol),'target_pending':D(high,kk),'carry_match':D(cc,d)}
        goals={name+'_'+bound:value for name,digit in (('u',u),('v',v),('a',a),('z',kk))
               for bound,value in (('lo',digit),('hi',D(D(base,O),digit)))}
        goals['input_noncritical']=D(D(base,C(2)),symbol) if source in ('A','C') else D(symbol,base)
        goals['second_noncritical']=D(total,base) if source in ('A','C') else D(D(base,C(2)),total)
        assert cell['input']==list(symbol) and cell['second_sum']==list(total)
        assert cell['identities']==norm(identities) and set(cell['identity_proofs'])==set(identities)
        assert cell['goals']==norm(goals) and set(cell['proofs'])==set(goals)
        for name,value in identities.items():
            assert len(cell['identity_proofs'][name])==2
            combination(constraints,value,cell['identity_proofs'][name][0])
            combination(constraints,M(-1,value),cell['identity_proofs'][name][1]);checks+=2
        for name,value in goals.items():
            combination(constraints,value,cell['proofs'][name]);checks+=1
        live+=1
    assert (live,dead,cuts_checked)==(12,12,201)
    return {'integer_parameter_cells':len(cells),'feasible_cells':live,'infeasible_cells':dead,
            'integer_rounding_cuts_checked':cuts_checked,'rational_witnesses_checked':checks}


def nonnegative_for_all_m(term,minimum):
    assert term[1]==0 and term[0]>=0 and term[0]*minimum+term[2]>=0


def verify_exceptional(rows):
    assert [(r['parity'],r['class']) for r in rows]==[(p,k) for p in (0,1) for k in ('E','G','R','T')]
    for row in rows:
        p,kind=row['parity'],row['class'];base=(2,0,p);minimum=2 if p==0 else 1
        flags=FLAGS[kind]
        pending={'E':(1,0,p-1),'G':(1,0,0),'R':Z,'T':D(base,O)}[kind]
        target={'E':(0,1-p,1,0),'G':(1,p,0,1),'R':(1,0,0,0),'T':(0,1,1,1)}[kind]
        assert row['source_flags']==list(flags) and row['source_pending']==list(pending)
        assert row['target_flags']==list(target)
        c,d,e,f=flags;cc,dd,ee,ff=target
        symbol=A(M(1+d,base),M(-1,pending),C(-1-dd))
        u=A(symbol,C(c),M(-cc,base));v=A(symbol,C(dd),M(-d,base));total=A(u,v)
        a=A(total,C(e),M(-ee,base));high=A(total,C(ff),M(-f,base))
        assert row['input_symbol']==list(symbol) and row['digits']==norm([u,v,a,high])
        assert A(a,pending)==symbol
        for digit in (pending,u,v,a,high):
            nonnegative_for_all_m(digit,minimum)
            nonnegative_for_all_m(D(D(base,O),digit),minimum)
        if kind in ('E','G'):
            assert total==D(base,O)
        assert high==(D(base,O) if kind in ('E','R') else Z)
    return {'exceptional_affine_edges':len(rows),'unbounded_digit_ranges_checked':True}


def verify_modular_identities():
    identities=0
    for parity,c,d,dd,ff in product((0,1),repeat=5):
        base=(2,0,parity);modulus=A(M(2,base),C(7));k=(0,1,0);f=1-d
        symbol=A(M(1+d,base),M(-1,k),C(-1-dd))
        total=A(M(2,symbol),C(c+dd),M(-2*d,base))
        high=A(total,C(ff),M(-f,base))
        w=A(k,M(c,A(base,C(3))),C(d-f-1),M(-1,base))
        next_w=A(high,M(d,A(base,C(3))),C(dd-ff-1),M(-1,base))
        assert A(next_w,M(2,w))==M(c+d-1,modulus)
        identities+=1
    odd_modulus=(4,0,9);odd_g=(1,0,2);odd_e=(3,0,7)
    assert D(M(-8,odd_g),C(2))==M(-2,odd_modulus)
    assert D(M(4,odd_e),O)==M(3,odd_modulus)
    assert A(M(4,odd_g),O)==odd_modulus
    even_modulus=(4,0,7);even_e=(3,0,5);even_g=(1,0,2)
    assert D(M(-2,even_e),(2,0,4))==M(-2,even_modulus)
    assert D(M(-2,even_g),(2,0,3))==M(-1,even_modulus)
    assert D(M(4,even_e),D(even_modulus,O))==M(2,even_modulus)
    assert D(M(4,even_g),O)==even_modulus
    assert D(even_modulus,M(4,(1,0,1)))==C(3)
    # Interval partitions include exactly the listed absent or exceptional
    # points. Adjacent endpoints agree symbolically for unbounded m.
    partitions=[
        [(Z,Z),(O,(1,0,0)),((1,0,1),(1,0,1)),((1,0,2),(1,0,2)),
         ((1,0,3),(2,0,2)),((2,0,3),(2,0,4)),((2,0,5),(3,0,4)),
         ((3,0,5),(3,0,5)),((3,0,6),(3,0,6)),((3,0,7),(4,0,6))],
        [(Z,Z),(O,(1,0,1)),((1,0,2),(1,0,2)),((1,0,3),(2,0,3)),
         ((2,0,4),(2,0,5)),((2,0,6),(3,0,6)),((3,0,7),(3,0,7)),
         ((3,0,8),(4,0,8))]]
    for partition,minimum in zip(partitions,(2,1)):
        for i,(lower,upper) in enumerate(partition):
            nonnegative_for_all_m(D(upper,lower),minimum)
            if i:
                assert lower==A(partition[i-1][1],O)
    return {'ordinary_modular_identities':identities,'odd_trap_identities':3,
            'even_shortcut_and_obstruction_identities':5,
            'unbounded_interval_partitions_checked':True,'finite_parameter_cutoff_used':False}


def modular_prediction(base):
    if base%2:
        return False
    modulus=2*base+7;half=base//2;residue=2;orbit=[]
    while residue not in orbit:
        orbit.append(residue);residue=-2*residue%modulus
    assert residue==2
    return half+1 not in orbit and modulus-half-1 not in orbit


def verify_buffer_record(record):
    base=record['base'];modulus=2*base+7;half=base//2
    assert base>=4 and base%2==0 and record['modulus']==modulus and modular_prediction(base)
    states={}
    for kind in KINDS:
        pending_values=(range(half) if kind in ('A','C') else range(half,base) if kind in ('B','D')
                        else (half-1,) if kind=='E' else (half,))
        for pending in pending_values:
            state=FLAGS[kind]+(pending,);c,d,e,f,k=state
            coordinate=(k+(base+3)*c+d-f-base-1)%modulus
            assert coordinate not in states
            states[coordinate]=(kind,state)
    assert set(range(modulus))-set(states)=={0,half+1,modulus-half-1,base+3,base+4}
    current,seen,pattern=2,set(),[]
    for row in record['root_cycle']:
        assert current not in seen;seen.add(current)
        kind,state=states[current]
        target=(4*current if kind in ('E','G') else -2*current)%modulus
        target_kind,target_state=states[target]
        symbol=base*(1+state[1])-state[4]-1-target_state[1]
        expected={'coordinate':current,'class':kind,'state':state,'input_symbol':symbol,
                  'target_coordinate':target,'target_class':target_kind,'target_state':target_state,
                  'skipped_residue':-2*current%modulus if kind in ('E','G') else None}
        assert row==norm(expected)
        assert (symbol,target_state) in independent_edges(base,state,symbol)
        assert symbol!=base-1
        pattern.append(symbol);current=target
    assert current==2 and pattern and record['pattern']==pattern
    assert pattern[0]==(2 if base==4 else base-3)
    graph=record['buffer_graph']
    assert graph['base']==base and graph['pattern']==pattern
    result=check_buffer(graph)
    return {'base':base,'modulus':modulus,'root_period':len(pattern),
            'phase_states':result['states'],'phase_edges':result['edges'],
            'prefix_pairs_lost_per_map':1}


def verify_progressions(rows):
    assert [(r['base_residue'],r['base_modulus'],r['divisor_of_classification_modulus']) for r in rows]==[(4,6,3),(12,62,31),(18,86,43)]
    for row in rows:
        q=row['divisor_of_classification_modulus'];residue=1;values=set()
        while residue not in values:
            values.add(residue);residue=2*residue%q
        signed=sorted(values|{(-v)%q for v in values})
        assert row['signed_powers_of_two']==signed and 3%q not in signed
        assert (2*row['base_residue']+7)%q==0 and 2*row['base_modulus']%q==0
        assert row['base_residue']%2==row['base_modulus']%2==0
    return rows


def finite_controls(records):
    cases=steps=0
    for row in records:
        base,pattern=row['base'],row['pattern']
        for pairs in (1,len(pattern),len(pattern)+1):
            sums=[pattern[i%len(pattern)] for i in range(pairs)]
            for mirrored in (False,True):
                for center in ((),(0,),(base-1,),(0,base-1),(base-1,0),(base-1,base-1)):
                    low=[min(s,base-1) for s in sums];high=[s-a for s,a in zip(sums,low)]
                    if mirrored:low,high=high,low
                    digits=low+list(center)+high[::-1];width=len(digits)
                    value=sum(d*base**i for i,d in enumerate(digits))
                    result=plateau(value,width,base)
                    assert result is not None and prefix(*result,base,pairs-1)==sums[:-1]
                    cases+=1
        pairs=2*len(pattern)+1; width=2*pairs
        sums=[pattern[i%len(pattern)] for i in range(pairs)]
        value=sum(min(s,base-1)*base**i+max(0,s-base+1)*base**(width-1-i) for i,s in enumerate(sums))
        for step in range(pairs):
            assert prefix(value,width,base,pairs-step)==sums[:pairs-step]
            result=plateau(value,width,base);assert result is not None
            value,width=result;steps+=1
    return {'finite_center_and_split_controls':cases,'guaranteed_maps_replayed':steps,
            'finite_controls_used_as_unbounded_proof':False}


def validate(data,controls=True):
    assert data['schema']=='stationary-arithmetic-classification-v1'
    assert data['checkpoint']==CHECKPOINT and data['checkpoint_sha256']==CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings']==1068
    for key in ('all_odd_bases_stationary_ray_excluded','even_stationary_ray_iff_three_not_signed_power_two',
                'all_positive_even_bases_have_robust_buffers','arbitrary_finite_centers_and_digit_splits',
                'complete_stationary_transducer_classification_asserted'):
        assert data[key] is True
    for key in ('all_plateau_mechanisms_classified','one_fixed_finite_seed_infinite_survival_asserted',
                'ordinary_lychrel_existence_asserted'):
        assert data[key] is False
    assert data['classification_modulus_formula']=='2b+7' and data['prefix_pairs_lost_per_map']==1
    symbolic={'live_state_classification':verify_live(data['live_state_cells']),
              'even_edge_existence':verify_even(data['even_transition_cells']),
              'exceptional_edges':verify_exceptional(data['exceptional_edges']),
              'modular_identities':verify_modular_identities()}
    assert [g['base'] for g in data['fixed_graphs']]==list(range(2,97))
    fixed=[check_fixed(g) for g in data['fixed_graphs']]
    positive=[]
    for row in fixed:
        prediction=modular_prediction(row['base'])
        assert bool(row['cyclic_vertices'])==prediction
        if prediction:positive.append(row['base'])
    assert data['positive_even_bases_in_census']==positive
    assert [r['base'] for r in data['finite_positive_buffers']]==positive
    buffers=[verify_buffer_record(r) for r in data['finite_positive_buffers']]
    return {'symbolic_verification':symbolic,'fixed_graphs':fixed,'finite_positive_buffers':buffers,
            'positive_even_bases_in_census':positive,
            'sufficient_progressions':verify_progressions(data['sufficient_progressions']),
            'finite_controls':finite_controls(data['finite_positive_buffers']) if controls else None}


def main():
    path='results/stationary_arithmetic_classification_certificate.json.gz'
    data=json.loads(gzip.decompress((ROOT/path).read_bytes()))
    assert set(data['source_hashes'])==BOUND_FILES
    for name,expected in data['source_hashes'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest()==expected,name
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest()==CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==1068
    result=validate(data)
    scope={key:value for key,value in data.items() if key not in (
        'schema','live_state_cells','even_transition_cells','exceptional_edges','fixed_graphs',
        'finite_positive_buffers','source_hashes','sufficient_progressions','positive_even_bases_in_census')}
    report={'status':'stationary_arithmetic_classification_independently_verified',
            'certificate':path,'certificate_sha256':sha256((ROOT/path).read_bytes()).hexdigest(),
            'source_hashes':{name:sha256((ROOT/name).read_bytes()).hexdigest() for name in (
                'scripts/validate_stationary_arithmetic_classification.py',
                'scripts/validate_stationary_base_family.py','scripts/validate_stationary_plateau_buffers.py',
                'scripts/validate_binary_flexible_returns.py','scripts/validate_binary_guarded_returns.py')},
            **scope,**result}
    (ROOT/'results/stationary_arithmetic_classification_validation.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({key:value for key,value in report.items() if key not in (
        'source_hashes','fixed_graphs','finite_positive_buffers','finite_controls')}))
    print(json.dumps({'fixed_bases':len(result['fixed_graphs']),
                      'fixed_states':sum(r['states'] for r in result['fixed_graphs']),
                      'fixed_edges':sum(r['edges'] for r in result['fixed_graphs']),
                      'positive_buffers':len(result['finite_positive_buffers']),
                      'phase_states':sum(r['phase_states'] for r in result['finite_positive_buffers']),
                      'phase_edges':sum(r['phase_edges'] for r in result['finite_positive_buffers']),
                      **result['finite_controls']}))


if __name__=='__main__':
    main()
