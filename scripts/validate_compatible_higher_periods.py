"""Independently rebuild every period-four column and all complete graph bytes."""
from collections import defaultdict,deque
from functools import lru_cache
from hashlib import sha256
from itertools import product
import gzip,json
from pathlib import Path
import subprocess
import sys
import tempfile
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT='results/interface_checkpoint_verification.json'
CHECKPOINT_SHA='1562310819206ba3f5e84a857aaf4f34bb99bd932b2ac24d7fc1b216abcd04bc'
CERTIFICATE='results/compatible_higher_periods_certificate.json.gz'
BOUND_FILES={CHECKPOINT,'docs/compatible-higher-periods.md',
 'lychrelf/compatible_higher_periods.py','scripts/compatible_higher_periods_graph.cpp',
 'scripts/check_compatible_higher_periods_graph.cpp','scripts/compatible_base122_f_scout.cpp',
 'results/compatible_base122_f_scout.jsonl','results/compatible_base122_broad_f_scout.jsonl',
 'scripts/certify_compatible_higher_periods.py','lychrelf/stationary_plateau_buffers.py',
 'scripts/validate_compatible_higher_periods.py','tests/test_compatible_higher_periods.py',
 'lychrelf/quaternary_recurrent_interfaces.py','docs/compatible-temporal-heads.md',
 'docs/base122-head-basin.md','docs/auxiliary-head-embeddings.md',
 'scripts/validate_binary_guarded_returns.py','scripts/validate_binary_flexible_returns.py'}
HEAD=(119,126,111,141,82,77,88,66,109,146,72,96,171,144,75,91,60)


def digest(path):
    value=sha256()
    with Path(path).open('rb') as source:
        for block in iter(lambda:source.read(1<<20),b''):value.update(block)
    return value.hexdigest()


def rebuild():
    with tempfile.TemporaryDirectory(prefix='compatible_higher_checker_') as temporary:
        folder=Path(temporary);executable=folder/'checker';binary=folder/'graph.bin';summary=folder/'summary.json'
        subprocess.run(['g++','-std=c++17','-O3',str(ROOT/'scripts/check_compatible_higher_periods_graph.cpp'),
                        '-o',str(executable)],check=True)
        subprocess.run([str(executable),str(binary),str(summary)],check=True,capture_output=True)
        return json.loads(summary.read_text()),digest(binary)


def decode(code):
    return tuple(tuple((q>>j)&1 for j in range(4))+(q>>4,)
                 for phase in range(4) for q in ((code>>(11*phase))&2047,))


@lru_cache(None)
def literal_columns(q,symbol):
    a,d,e,f,k=q
    answer=[]
    for A,D,E,F in product((0,1),repeat=4):
        u=symbol+a-122*A;v=symbol+D-122*d
        low=u+v+e-122*E;high=u+v+F-122*f
        if all(0<=x<122 for x in (u,v,low,high)):
            answer.append((low+k,(A,D,E,F,high)))
    return answer


def pack(rows):
    return sum((q[0]+2*q[1]+4*q[2]+8*q[3]+16*q[4])<<(11*i) for i,q in enumerate(rows))


def live_outgoing(rows,live_codes):
    result=set()
    for first in range(243):
        paths=[(first,(),0)]
        for phase,q in enumerate(rows):
            paths=[(output,targets+(target,),word|(symbol<<(8*phase)))
                   for symbol,targets,word in paths for output,target in literal_columns(q,symbol)]
        for final,targets,word in paths:
            key=pack(targets)
            if final==first and key in live_codes:result.add((live_codes[key],word))
    return result


def components(edges):
    """Iterative two-pass SCC decomposition, independent of producer Tarjan."""
    outgoing,incoming=defaultdict(set),defaultdict(set);vertices=set()
    for source,target in edges:
        outgoing[source].add(target);incoming[target].add(source);vertices.update((source,target))
    seen=set();order=[]
    for root in sorted(vertices):
        if root in seen:continue
        seen.add(root);stack=[(root,iter(sorted(outgoing[root])))]
        while stack:
            source,it=stack[-1];target=next(it,None)
            if target is None:order.append(source);stack.pop()
            elif target not in seen:seen.add(target);stack.append((target,iter(sorted(outgoing[target]))))
    seen=set();result=[]
    for root in reversed(order):
        if root in seen:continue
        seen.add(root);stack=[root];part=[]
        while stack:
            source=stack.pop();part.append(source)
            for target in incoming[source]:
                if target not in seen:seen.add(target);stack.append(target)
        if len(part)>1 or root in outgoing[root]:result.append(tuple(sorted(part)))
    return sorted(result)


def words(edges):
    return [[(w>>(8*j))&255 for _,_,w in edges] for j in range(4)]


def check_graph_and_analysis(graph,analysis):
    assert graph['complete'] is True and graph['state_cap_used'] is False
    assert graph['states_count']==10764699 and graph['edges_count']==10769116
    assert graph['maximum_dead_rank']==analysis['maximum_global_dead_rank']==186
    assert analysis['live_prefix_margin']==187 and analysis['exact_noncritical_center_forcing_radius']==231
    states=dict(graph['live_states']);codes={code:i for i,code in states.items()}
    assert len(states)==len(codes)==len(graph['live_states'])==2044
    assert graph['live_states']==[list(row) for row in sorted(states.items())]
    assert [i for i in states if i<16]==[15] and decode(states[15])==((0,0,1,1,1),)*4
    outgoing=defaultdict(set)
    assert len(graph['live_edges'])==2065
    for source,target,word in graph['live_edges']:
        assert source in states and target in states and type(word) is int and 0<=word<2**32
        assert (target,word) not in outgoing[source];outgoing[source].add((target,word))
    for source,code in states.items():
        assert type(source) is int and 0<=source<graph['states_count']
        assert type(code) is int and 0<=code<2**44
        assert all(q[4]<122 for q in decode(code))
        assert outgoing[source]==live_outgoing(decode(code),codes)
        assert outgoing[source]
    seen={15};queue=deque(seen)
    while queue:
        for target,_ in outgoing[queue.popleft()]:
            if target not in seen:seen.add(target);queue.append(target)
    assert seen==set(states)
    parts=components((s,t) for s,t,_ in graph['live_edges'])
    expected=[]
    for part in parts:
        members=set(part)
        expected.append({'vertices':list(part),'internal_edges':sum(
            s in members and t in members for s,t,_ in graph['live_edges'])})
    assert analysis['cyclic_components']==expected
    assert sorted((len(r['vertices']),r['internal_edges']) for r in expected)==[(8,8),(22,26),(24,25),(808,808),(808,808)]
    assert analysis['nonstationary_live_edges']==sum(len(set((w>>(8*j))&255 for j in range(4)))>1
                                                   for _,_,w in graph['live_edges'])==2036
    layers=graph['prefix_layers']
    assert len(layers)==18 and layers[0]==list(range(16))
    assert all(layer==sorted(set(layer)) and all(type(x) is int and 0<=x<graph['states_count'] for x in layer)
               for layer in layers)
    assert len(layers[-1])==7361
    ranks=graph['last_layer_dead_ranks']
    assert [s for s,_ in ranks]==sorted(set(layers[-1])-set(states)) and len(ranks)==7358
    assert all(type(r) is int and 0<=r<graph['states_count'] for _,r in ranks)
    assert analysis['maximum_dead_rank_after_seventeen']==max(r for _,r in ranks)==49
    assert analysis['four_map_forcing_radius']==67
    assert analysis['live_states_after_seventeen']==sorted(set(layers[-1])&set(states))
    assert len(analysis['live_states_after_seventeen'])==3
    paths=[()]
    for _ in range(17):
        paths=[path+((s,t,w),) for path in paths for s in (path[-1][1] if path else 15,)
               for t,w in sorted(outgoing[s])]
    heads=sorted(words(path) for path in paths)
    assert heads==analysis['allowed_seventeen_pair_phase_heads'] and len(heads)==3
    assert heads[0]==[list(HEAD)]*4
    assert heads[1][0]==heads[1][2]==heads[2][1]==heads[2][3]
    assert heads[1][1]==heads[1][3]==heads[2][0]==heads[2][2]
    assert heads[1][0]!=heads[1][1] and all(h[1]!=HEAD[1] for h in heads[1])
    assert [ray['component_size'] for ray in analysis['necessary_rays']]==[8,808]
    for ray,prefix_length,cycle_length in zip(analysis['necessary_rays'],(44,89),(8,808)):
        prefix,cycle=ray['prefix_edges'],ray['cycle_edges']
        assert len(prefix)==prefix_length and len(cycle)==cycle_length
        assert prefix[0][0]==15 and prefix[-1][1]==cycle[0][0] and cycle[-1][1]==cycle[0][0]
        for path in (prefix,cycle):
            for i,(s,t,w) in enumerate(path):
                assert (t,w) in outgoing[s]
                if i:assert s==path[i-1][1]
        assert ray['boundary_rows']==[list(q) for q in decode(states[cycle[0][0]])]
        assert ray['prefix_phase_words']==words(prefix) and ray['cycle_phase_words']==words(cycle)
        all_words=words(prefix+cycle)
        assert all_words[0]!=all_words[2], 'the displayed ray must have primitive temporal period four'
    eight=set(next(part for part in parts if len(part)==8))
    work=[path for path in paths if words(path)!=[list(HEAD)]*4]
    noncritical=[]
    while work:
        path=work.pop();source=path[-1][1]
        if source in eight:noncritical.append(path);continue
        assert len(path)<44
        work.extend(path+((source,t,w),) for t,w in outgoing[source])
    assert len(noncritical)==4 and all(len(path)==44 for path in noncritical)
    assert analysis['noncritical_ray_prefixes']==[[list(edge) for edge in path] for path in sorted(noncritical)]
    short=analysis['necessary_rays'][0]
    reference=words(short['prefix_edges'])
    assert sorted(words(path) for path in noncritical)==sorted(reference[i:]+reference[:i] for i in range(4))
    assert short['boundary_rows']==[[1,1,0,1,10],[0,0,1,0,111]]*2
    assert short['cycle_phase_words'][0]==short['cycle_phase_words'][2]
    assert short['cycle_phase_words'][1]==short['cycle_phase_words'][3]
    long=analysis['necessary_rays'][1]
    assert long['cycle_phase_words'][0]!=long['cycle_phase_words'][2]
    literal_columns.cache_clear()
    return {'reachable_states':10764699,'complete_edges':10769116,'live_states':2044,
            'live_edges':2065,'nonstationary_live_edges':2036,'cyclic_component_sizes':[8,22,24,808,808],
            'four_map_forcing_radius':67,'allowed_phase_heads':3,'primitive_period_four_rays_checked':2,
            'noncritical_rays_exhausted':4,'global_dead_rank':186,'exact_center_forcing_radius':231}


def center_columns(value,width,row):
    digits=[]
    for _ in range(width):value,digit=divmod(value,122);digits.append(digit)
    first=[];carry=row[0]
    for x,y in zip(digits,reversed(digits)):
        carry,digit=divmod(x+y+carry,122);first.append(digit)
    if carry!=row[1]:return None
    answer=[];carry=row[2]
    for x,y in zip(first,reversed(first)):
        carry,digit=divmod(x+y+carry,122);answer.append(digit)
    if carry!=row[3]:return None
    answer.append(row[4])
    return sum(d*122**i for i,d in enumerate(answer))


def check_centers(records,broad=False):
    expected=[]
    for width in range(3):
        M=122**width;valid=0;branches=[0,0]
        for c in range(M):
            possible=[(f,center_columns(c,width,(1,1,0,f,9+f))) for f in ((0,1) if broad else (1,))]
            found=[(f,x) for f,x in possible if x is not None]
            paired=[(f,center_columns(M-1-c,width,(0,0,1,f,111+f))) for f in ((0,1) if broad else (0,))]
            opposite=[(f,y) for f,y in paired if y is not None]
            assert len(found)<=1 and len(opposite)<=1
            x=found[0][1] if found else None;y=opposite[0][1] if opposite else None
            assert (x is None)==(y is None)
            if x is not None:
                valid+=1;branches[found[0][0]]+=1
                assert x+y==122*M-1 and found[0][0]+opposite[0][0]==1
        row={'width':width,'sources':M,'defined_phase_zero_sources':valid}
        if broad:row['terminal_branch_counts']=branches
        expected.append(row)
    assert records==expected
    if broad:assert [r['terminal_branch_counts'] for r in records]==[[1,0],[30,31],[5612,1891]]
    return sum(r['sources'] for r in expected)


def check_boundary_layers(records,ray):
    expected=[]
    for kind,key in (('head','prefix_phase_words'),('tail','cycle_phase_words')):
        patterns=ray[key]
        for phase in range(4):
            terminals=([(1,1,0,f,9+f) for f in (0,1)] if phase%2==0 else
                       [(0,0,1,f,111+f) for f in (0,1)])
            for branch in (0,1):
                root=(0,0,1,branch,branch) if kind=='head' else terminals[branch]
                layers=[[root]]
                for i,symbol in enumerate(patterns[phase]):
                    states=set()
                    for q in layers[-1]:
                        for output,target in literal_columns(q,symbol):
                            if output==patterns[(phase+1)%4][i]:states.add(target)
                    layers.append(sorted(states))
                allowed=branch==1 if kind=='head' else branch==1-phase%2
                assert layers[-1]==terminals if allowed else layers[-1]==[]
                expected.append({'kind':kind,'phase':phase,'starting_branch':branch,
                                 'layers':[[list(q) for q in layer] for layer in layers]})
    assert records==expected
    return len(expected)


def validate(data,bindings=True,rebuild_graph=True):
    if bindings:
        assert data['checkpoint']==CHECKPOINT and data['checkpoint_sha256']==CHECKPOINT_SHA
        assert digest(ROOT/CHECKPOINT)==CHECKPOINT_SHA
        assert data['preserved_non_overview_bindings']==preserve(json.loads((ROOT/CHECKPOINT).read_text()))==1389
        assert set(data['source_hashes'])==BOUND_FILES
        for name,expected in data['source_hashes'].items():assert digest(ROOT/name)==expected,name
    assert data['schema']=='compatible-higher-periods-v1' and data['base']==122 and data['temporal_period']==4
    for flag in ('primitive_period_four_necessary_rays_exist','three_head_finite_window_implication',
                 'coordinatewise_period_four_three_head_alternatives','center_complement_conjugacy_all_widths',
                 'broad_center_head_construction_all_widths','broad_to_narrow_padding_all_widths',
                 'broad_narrow_infinite_seed_existence_equivalent',
                 'noncritical_period_four_necessary_rays_are_four_rotations',
                 'period_four_limit_forces_raw_core_or_new_center_persistence'):
        assert data[flag] is True
    for flag in ('infinite_finite_Q_seed_asserted','finite_center_realization_of_necessary_rays_asserted',
                 'all_temporal_periods_classified','period_four_actual_head_avoidance_orbit_asserted',
                 'ordinary_lychrel_existence_asserted'):
        assert data[flag] is False
    if rebuild_graph:
        rebuilt,binary_sha=rebuild()
        assert rebuilt==data['graph'],'complete graph summary differs'
        assert binary_sha==data['complete_graph_binary_sha256'],'complete state/edge/rank bytes differ'
    report=check_graph_and_analysis(data['graph'],data['analysis'])
    checked=check_centers(data['center_complement_controls'])
    broad_checked=check_centers(data['broad_center_complement_controls'],broad=True)
    boundary_cases=check_boundary_layers(data['complete_center_boundary_layers'],data['analysis']['necessary_rays'][0])
    return {'status':'compatible_higher_periods_independently_verified',**report,
            'full_graph_reconstructed':rebuild_graph,'center_control_sources':checked,
            'broad_center_control_sources':broad_checked,'complete_head_tail_boundary_cases':boundary_cases,
            'broad_narrow_infinite_seed_existence_equivalent':True,
            'imports_producer_arithmetic':False,'graph_enumeration_and_rank_algorithm_shared_conventions':True,
            'written_all_width_implications_checked_separately':True,
            'infinite_finite_Q_seed_asserted':False,'ordinary_lychrel_existence_asserted':False}


def main():
    data=json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    report=validate(data)
    report.update(certificate=CERTIFICATE,certificate_sha256=digest(ROOT/CERTIFICATE),
                  checkpoint=CHECKPOINT,checkpoint_sha256=CHECKPOINT_SHA,preserved_non_overview_bindings=1389)
    (ROOT/'results/compatible_higher_periods_validation.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__=='__main__':main()
