#!/usr/bin/env python3
"""Certify the all-period obstruction to fixed heads around base-four all-twos centers."""
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.temporal_plateau_buffers import temporal_graph

CLASSES={
    'R':[(1,0,0,0,0),(1,0,0,1,1)],
    'T':[(1,0,0,0,3)],
    'B':[(0,1,1,0,0),(0,1,1,1,1)],
    'E':[(0,0,1,0,1),(0,0,1,1,2)],
    'F':[(0,1,1,0,3)],
}
EXPECTED={
    'R':{0:{1,2},1:{1,3,4},2:{2,3},3:{3,4}},
    'T':{0:{4,5},1:{6},3:{6}},
    'B':{3:{0,1},4:{1,2},5:{0,1,3},6:{2,3}},
    'E':{0:{2,3},1:{1,2,4},2:{3,4},3:{5}},
    'F':{3:{3},4:{4,5},5:{3,6}},
}


def edges(q,s):
    c,d,e,f,k=q
    for cc,dd,ee,ff in product((0,1),repeat=4):
        u=s+c-4*cc
        v=s+dd-4*d
        a=u+v+e-4*ee
        z=u+v+ff-4*f
        if all(0<=digit<4 for digit in (u,v,a,z)):
            yield a+k,(cc,dd,ee,ff,z)


def main():
    records=[]
    for name,states in CLASSES.items():
        raw=[{'source':list(q),'input':s,'output':t,'target':list(target)}
             for q in states for s in range(7) for t,target in edges(q,s)]
        relation={}
        for row in raw:
            relation.setdefault(row['input'],set()).add(row['output'])
        assert relation==EXPECTED[name]
        reach=[[False]*7 for _ in range(7)]
        for source,targets in relation.items():
            for target in targets:reach[source][target]=True
        for k in range(7):
            for a in range(7):
                for b in range(7):reach[a][b]|=reach[a][k] and reach[k][b]
        assert not any(a!=b and reach[a][b] and reach[b][a] for a in range(7) for b in range(7))
        loops=[s for s in range(7) if reach[s][s]]
        assert loops=={'R':[1,2,3],'T':[],'B':[],'E':[1],'F':[3,4]}[name]
        cyclic=[row for row in raw if row['input']==row['output']]
        records.append({'class':name,'states':[list(q) for q in states],'complete_edges':raw,
                        'complete_symbol_relation':{str(s):sorted(ts) for s,ts in sorted(relation.items())},
                        'closed_walks_are_single_symbol_loops':True,'loop_symbols':loops,
                        'cyclic_edges':cyclic})
    # The cyclic transitions must stay in one declared common class per row.
    table=[('R',1,CLASSES['R'][1],CLASSES['B']),('R',2,CLASSES['R'][1],CLASSES['E']),
           ('R',3,CLASSES['R'][0],CLASSES['T']),('E',1,CLASSES['E'][0],CLASSES['F']),
           ('F',3,CLASSES['F'][0],CLASSES['F']),('F',4,CLASSES['F'][0],CLASSES['R'])]
    for name,s,source,targets in table:
        actual={(q,target) for q in CLASSES[name] for t,target in edges(q,s) if t==s}
        assert actual=={(source,target) for target in targets}
    D=(1,1,0,0,2)
    assert D not in [q for states in CLASSES.values() for q in states]
    assert (4,D) in set(edges(D,4))
    controls=[]
    for period in range(1,9):
        graph=temporal_graph(4,period)
        assert graph['complete'] and tuple([D]*period) not in graph['states']
        assert len(graph['states'])==3*2**period+2 and len(graph['edges'])==3*2**period+3
        assert all(len(set(symbols))==1 for source,target,symbols in graph['edges'])
        controls.append({'period':period,'states':len(graph['states']),'edges':len(graph['edges']),
                         'all_phase_inner_D_reached':False,'all_edge_phase_symbols_equal':True})
    paths=['docs/quaternary-auxiliary-embedding-obstruction.md',
           'scripts/certify_quaternary_auxiliary_obstruction.py',
           'scripts/validate_auxiliary_image_restrictions.py','tests/test_auxiliary_image_restrictions.py',
           'lychrelf/temporal_plateau_buffers.py','lychrelf/stationary_plateau_buffers.py']
    result={'schema':'quaternary-auxiliary-embedding-obstruction-v1',
            'all_finite_temporal_periods_excluded_for_fixed_head_all_twos_embedding':True,
            'every_temporally_periodic_necessary_P_ray_is_stationary':True,
            'local_class_certificates':records,'all_twos_inner_state':list(D),
            'temporal_graph_controls':controls,'finite_period_controls_used_as_universal_proof':False,
            'ordinary_lychrel_nonexistence_asserted':False,
            'aperiodic_or_moving_head_architectures_excluded':False,
            'source_hashes':{p:sha256((ROOT/p).read_bytes()).hexdigest() for p in paths}}
    (ROOT/'results/quaternary_auxiliary_embedding_obstruction.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ('schema','all_finite_temporal_periods_excluded_for_fixed_head_all_twos_embedding','every_temporally_periodic_necessary_P_ray_is_stationary')}))


if __name__=='__main__':main()
