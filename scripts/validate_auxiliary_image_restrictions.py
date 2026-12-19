#!/usr/bin/env python3
"""Independently reconstruct Q image languages and the quaternary embedding obstruction."""
from collections import defaultdict
from hashlib import sha256
import gzip
from itertools import product
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]


def inverse_table(base):
    """Enumerate first raw sums; do not use the producer's half-difference inversion."""
    result=defaultdict(set)
    for alpha,beta,a,c,aa,cc in product((0,1),repeat=6):
        state=(alpha,beta,a,c)
        for raw in range(2*base-1):
            low=raw+a-base*aa
            high=raw+cc-base*c
            if not(0<=low<base and 0<=high<base):continue
            alphan,output_low=divmod(low+high+alpha,base)
            for betan in (0,1):
                output_high=low+high+betan-base*beta
                if 0<=output_high<base:
                    result[state,output_low,output_high].add((alphan,betan,aa,cc))
    return result


def advance(table,base,states,symbol):
    result=set()
    for state in states:
        if state is None:
            for top in (0,1):
                if 0<=symbol-top<base:result.add((1,top,0,0,symbol-top))
            continue
        quad,pending=state[:4],state[4]
        for low in range(base):
            high=symbol-low
            if not 0<=high<base:continue
            result.update(q+(low,) for q in table.get((quad,pending,high),()))
    return frozenset(result)


def accepts(table,base,state,middle):
    if state is None:return middle==1
    alpha,beta,a,c,pending=state
    if middle is not None:
        return any(x==y and u==v for x,y,u,v in table.get((state[:4],pending,middle),()))
    # Independently enumerate the original source's central digit.
    for original in range(base):
        intermediate=2*original+a-base*c
        if 0<=intermediate<base and 2*intermediate+alpha-base*beta==pending:
            return True
    return False


def reverse_literal(value,width,base):
    text=[]
    for _ in range(width):
        value,digit=divmod(value,base)
        text.append(digit)
    answer=0
    for digit in text:answer=base*answer+digit
    return answer


def verify_literal_image_controls(rows):
    assert len(rows)==25
    input_total=target_total=0
    for row,(base,width) in zip(rows,product((2,3,4,5,19),range(1,6))):
        actual=set()
        for value in range(base**(width-1)):
            first=value+reverse_literal(value,width-1,base)
            if first>=base**(width-1):continue
            output=first+reverse_literal(first,width-1,base)+1
            word=[]
            for _ in range(width):output,digit=divmod(output,base);word.append(digit)
            actual.add((tuple(word[i]+word[-i-1] for i in range(width//2)),
                        word[width//2] if width%2 else None))
        table=inverse_table(base);predicted=set()
        for pairs in product(range(2*base-1),repeat=width//2):
            states=frozenset({None})
            for symbol in pairs:states=advance(table,base,states,symbol)
            for middle in (range(base) if width%2 else (None,)):
                if any(accepts(table,base,q,middle) for q in states):predicted.add((pairs,middle))
        assert actual==predicted
        targets=(2*base-1)**(width//2)*base**(width%2)
        assert row=={'base':base,'target_width':width,
                     'source_radial_inputs':(2*base-1)**((width-1)//2)*base**((width-1)%2),
                     'all_radial_targets_checked':targets,'radial_image_targets':len(actual)}
        input_total+=base**(width-1);target_total+=targets
    return {'all_literal_source_values_replayed':input_total,'all_radial_targets_replayed':target_total}


def source_hashes(record):
    for path,expected in record['source_hashes'].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest()==expected,path


def verify_image_report(report,graph):
    assert report['schema']=='auxiliary-image-restrictions-v1'
    assert report['status']=='exact_language_controls_passed'
    assert report['image_definition']=='exists a literal Q predecessor for at least one target digit split'
    for name in ('ordinary_lychrel_existence_asserted','universal_Q_termination_asserted',
                 'finite_samples_used_as_all_width_proof'):
        assert report[name] is False
    assert report['all_positive_padding_counts_have_same_residual_language'] is True
    assert report['base4_all_ones_infinite_Q_orbit_proved'] is True
    assert report['base4_finite_all_ones_controls']==129
    table=inverse_table(19)
    state=frozenset({None})
    for symbol in (16,23,9):state=advance(table,19,state,symbol)
    expected=frozenset(((0,0,1,0,1),(0,1,1,0,0),(1,0,1,0,2),(1,1,1,0,1)))
    assert state==expected
    repeated=state
    for symbol in (16,23,9):repeated=advance(table,19,repeated,symbol)
    assert repeated==state
    assert report['base19_stationary_image_states']==[list(s) for s in sorted(expected)]
    assert report['base19_padding']==[16,23,9]
    assert graph['base']==19 and graph['padding']==[16,23,9] and graph['initial']==0
    states=[frozenset(tuple(s) for s in rows) for rows in graph['states']]
    assert len(states)==len(set(states))==report['residual_dfa_states']==793
    assert states[0]==expected
    assert len(graph['transitions'])==len(graph['even_accepting'])==len(graph['odd_centers'])==793
    index={s:i for i,s in enumerate(states)}
    for i,s in enumerate(states):
        expected_row=[]
        for symbol in range(37):
            target=advance(table,19,s,symbol)
            assert target in index
            expected_row.append(index[target])
        assert graph['transitions'][i]==expected_row
        assert graph['even_accepting'][i]==any(accepts(table,19,q,None) for q in s)
        assert graph['odd_centers'][i]==[d for d in range(19) if any(accepts(table,19,q,d) for q in s)]
    reached={0};queue=[0]
    for i in queue:
        for target in graph['transitions'][i]:
            if target not in reached:reached.add(target);queue.append(target)
    assert len(reached)==793
    counts={0:1};rows=[]
    for pairs in range(17):
        for parity in (0,1):
            accepted=sum(n*(len(graph['odd_centers'][i]) if parity else graph['even_accepting'][i])
                         for i,n in counts.items())
            rows.append({'width':2*pairs+parity,'accepted':accepted,
                         'all_radial_centers':37**pairs*19**parity})
        next_counts=defaultdict(int)
        for i,n in counts.items():
            for target in graph['transitions'][i]:next_counts[target]+=n
        counts=next_counts
    assert report['residual_counts']==rows
    literal_controls=verify_literal_image_controls(report['literal_image_controls'])
    assert report['literal_image_source_inputs']==2429
    assert report['literal_image_targets_checked']==29129
    source_hashes(report)
    assert sha256((ROOT/report['residual_dfa_artifact']).read_bytes()).hexdigest()==report['residual_dfa_artifact_sha256']
    return {'states_rebuilt':793,'complete_symbol_transitions_rebuilt':793*37,
            'all_width_0_through_33_counts_rebuilt':True,'padding_fixed_point_verified':True,
            'imports_producer_arithmetic':False,'literal_controls':literal_controls}


def direct_edges(state,symbol):
    c,d,e,f,k=state
    cc,u=divmod(symbol+c,4)
    result=[]
    for dd in (0,1):
        v=symbol+dd-4*d
        if not 0<=v<4:continue
        ee,a=divmod(u+v+e,4)
        for ff in (0,1):
            z=u+v+ff-4*f
            if 0<=z<4:result.append((a+k,(cc,dd,ee,ff,z)))
    return result


def verify_obstruction_report(record):
    assert record['schema']=='quaternary-auxiliary-embedding-obstruction-v1'
    assert record['all_finite_temporal_periods_excluded_for_fixed_head_all_twos_embedding'] is True
    assert record['every_temporally_periodic_necessary_P_ray_is_stationary'] is True
    for name in ('finite_period_controls_used_as_universal_proof','ordinary_lychrel_nonexistence_asserted',
                 'aperiodic_or_moving_head_architectures_excluded'):
        assert record[name] is False
    classes={
        'R':[(1,0,0,0,0),(1,0,0,1,1)],'T':[(1,0,0,0,3)],
        'B':[(0,1,1,0,0),(0,1,1,1,1)],'E':[(0,0,1,0,1),(0,0,1,1,2)],'F':[(0,1,1,0,3)],
    }
    assert len(record['local_class_certificates'])==5
    total=0
    for row,(name,states) in zip(record['local_class_certificates'],classes.items()):
        assert row['class']==name and row['states']==[list(q) for q in states]
        actual={(q,s,t,z) for q in states for s in range(7) for t,z in direct_edges(q,s)}
        encoded={(tuple(r['source']),r['input'],r['output'],tuple(r['target'])) for r in row['complete_edges']}
        assert actual==encoded and len(encoded)==len(row['complete_edges'])
        assert row['cyclic_edges']==[r for r in row['complete_edges'] if r['input']==r['output']]
        relation={(s,t) for q,s,t,z in actual}
        assert row['complete_symbol_relation']=={str(s):sorted(t for u,t in relation if u==s)
                                                for s in sorted({s for s,t in relation})}
        # Independent reachability by DFS for every symbol.
        reachable=[]
        for start in range(7):
            seen={t for s,t in relation if s==start};pending=list(seen)
            for q in pending:
                for s,t in relation:
                    if s==q and t not in seen:seen.add(t);pending.append(t)
            reachable.append(seen)
        assert not any(a!=b and b in reachable[a] and a in reachable[b] for a in range(7) for b in range(7))
        assert row['loop_symbols']==[s for s in range(7) if s in reachable[s]]
        assert row['closed_walks_are_single_symbol_loops'] is True
        total+=len(actual)
    table=[('R',1,classes['R'][1],classes['B']),('R',2,classes['R'][1],classes['E']),
           ('R',3,classes['R'][0],classes['T']),('E',1,classes['E'][0],classes['F']),
           ('F',3,classes['F'][0],classes['F']),('F',4,classes['F'][0],classes['R'])]
    for name,s,source,targets in table:
        assert {(q,z) for q in classes[name] for t,z in direct_edges(q,s) if t==s}=={(source,z) for z in targets}
    D=(1,1,0,0,2)
    assert record['all_twos_inner_state']==list(D)
    assert D not in [q for qs in classes.values() for q in qs]
    assert (4,D) in direct_edges(D,4)
    assert record['temporal_graph_controls']==[
        {'period':p,'states':3*2**p+2,'edges':3*2**p+3,
         'all_phase_inner_D_reached':False,'all_edge_phase_symbols_equal':True} for p in range(1,9)]
    source_hashes(record)
    return {'complete_local_edges_rebuilt':total,'classes_rebuilt':5,
            'all_period_inductive_class_closure_verified':True,'imports_producer_arithmetic':False}


def main():
    names=['results/auxiliary_image_restrictions.json','results/quaternary_auxiliary_embedding_obstruction.json']
    image=json.loads((ROOT/names[0]).read_text())
    graph=json.loads(gzip.decompress((ROOT/image['residual_dfa_artifact']).read_bytes()))
    obstruction=json.loads((ROOT/names[1]).read_text())
    result={'schema':'auxiliary-image-restrictions-validation-v1','status':'independently_verified',
            'image_language':verify_image_report(image,graph),
            'quaternary_embedding_obstruction':verify_obstruction_report(obstruction),
            'ordinary_lychrel_existence_or_nonexistence_asserted':False,
            'artifacts_sha256':{p:sha256((ROOT/p).read_bytes()).hexdigest() for p in names}}
    (ROOT/'results/auxiliary_image_restrictions_validation.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))


if __name__=='__main__':main()
