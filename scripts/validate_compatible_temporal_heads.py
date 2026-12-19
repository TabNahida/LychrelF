"""Rebuild complete temporal-prefix edges from independent literal columns."""
from collections import defaultdict,deque
from functools import lru_cache
from hashlib import sha256
from itertools import product
import gzip,json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
CHECKPOINT='results/recurrence_checkpoint_verification.json'
CHECKPOINT_SHA='03a54a053f2753ef27956b10c388971f9250686c4578aab99c2a013be6db6c36'
HEAD=(119,126,111,141,82,77,88,66,109,146,72,96,171,144,75,91,60)
RETURN=(122,119,125,113,137,90,61)
BOUND_FILES={CHECKPOINT,'docs/compatible-temporal-heads.md',
 'lychrelf/compatible_temporal_heads.py','scripts/certify_compatible_temporal_heads.py',
 'scripts/validate_compatible_temporal_heads.py','tests/test_compatible_temporal_heads.py',
 'lychrelf/stationary_plateau_buffers.py','docs/base122-head-basin.md',
 'docs/critical-head-defects.md','docs/auxiliary-head-embeddings.md',
 'results/base122_head_basin_certificate.json.gz',
 'scripts/compatible_base26_center_scout.cpp','results/compatible_base26_center_scout.jsonl',
 'scripts/validate_binary_guarded_returns.py','scripts/validate_binary_flexible_returns.py'}


@lru_cache(None)
def local(base,state,symbol):
    a,d,e,f,pending=state
    A,u=divmod(symbol+a,base)
    result=[]
    for D,F in product((0,1),repeat=2):
        v=symbol+D-base*d
        if not 0<=v<base:continue
        E,low=divmod(u+v+e,base)
        high=u+v+F-base*f
        if 0<=high<base:
            result.append((low+pending,(A,D,E,F,high)))
    return result


def expected_edges(base,row):
    def extend(phase,symbol,initial,targets,word):
        if phase==len(row):
            if symbol==initial:yield targets,word
            return
        for output,target in local(base,row[phase],symbol):
            yield from extend(phase+1,output,initial,targets+(target,),word+(symbol,))
    return {edge for first in range(2*base-1) for edge in extend(0,first,first,(),())}


def verify_graph(row):
    base,period=row['base'],row['period']
    assert (base,period) in ((122,2),(122,3),(26,2))
    assert row['complete'] is True and row['state_cap_used'] is False
    states=[tuple(tuple(q) for q in st) for st in row['states']]
    assert len(states)==len(set(states))==row['state_count']
    for state in states:
        assert len(state)==period
        assert all(len(q)==5 and all(type(x) is int and x in(0,1) for x in q[:4])
                   and type(q[4]) is int and 0<=q[4]<base for q in state)
    roots=list(product(((0,0,1,0,0),(0,0,1,1,1)),repeat=period))
    assert states[:len(roots)]==roots and row['starts']==list(range(len(roots)))
    index={state:i for i,state in enumerate(states)}
    outgoing=defaultdict(set)
    assert len(row['edges'])==row['edge_count']
    for source,target,word in row['edges']:
        assert type(source) is int and 0<=source<len(states)
        assert type(target) is int and 0<=target<len(states)
        assert len(word)==period and all(type(x) is int and 0<=x<=2*base-2 for x in word)
        edge=(target,tuple(word))
        assert edge not in outgoing[source]
        outgoing[source].add(edge)
    for i,state in enumerate(states):
        found=expected_edges(base,state)
        assert all(target in index for target,_ in found)
        assert outgoing[i]=={(index[target],word) for target,word in found}
    seen=set(row['starts']);queue=deque(seen)
    while queue:
        for target,_ in outgoing[queue.popleft()]:
            if target not in seen:seen.add(target);queue.append(target)
    assert len(seen)==len(states)
    live=set(row['live_states'])
    assert row['live_states']==sorted(live)
    assert all(type(i) is int and 0<=i<len(states) for i in live)
    ranks=row['dead_path_ranks']
    assert len(ranks)==len(states)
    for i in range(len(states)):
        if i in live:
            assert ranks[i] is None and any(t in live for t,_ in outgoing[i])
        else:
            assert type(ranks[i]) is int and 0<=ranks[i]<len(states)
            assert all(t not in live for t,_ in outgoing[i])
            assert ranks[i]==max([0]+[ranks[t]+1 for t,_ in outgoing[i]])
    live_edges=[(s,t,w) for s in live for t,w in outgoing[s] if t in live]
    assert row['live_edge_count']==len(live_edges)
    summary={'base':base,'period':period,'states':len(states),'edges':row['edge_count'],
             'live_states':len(live),'live_edges':len(live_edges)}
    if base==122:
        assert tuple(row['head'])==HEAD and tuple(row['stationary_return_word'])==RETURN
        assert len(live)==24 and len(live_edges)==25
        assert all(len(set(states[i]))==1 for i in live)
        assert all(len(set(w))==1 for _,_,w in live_edges)
        assert row['all_live_phase_labels_equal'] is True
        assert [i for i in row['starts'] if i in live]==[2**period-1]
        source=2**period-1;visited=[];symbols=[]
        while source not in visited:
            visited.append(source)
            loops=[w for t,w in outgoing[source] if t==source and t in live]
            assert loops==([(121,)*period] if len(symbols)==17 else [])
            choices=sorted((t,w) for t,w in outgoing[source] if t in live and t!=source)
            assert len(choices)==1
            source,word=choices[0]
            symbols.append(word[0])
        assert source==2**period-1 and set(visited)==live and tuple(symbols)==HEAD+RETURN
        layers=[{(i,False) for i in row['starts']}]
        for required in HEAD:
            layers.append({(t,wrong or any(x!=required for x in w))
                           for s,wrong in layers[-1] for t,w in outgoing[s]})
        assert row['bad_prefix_layers']==[[list(x) for x in sorted(layer)] for layer in layers]
        bad=sorted({s for s,wrong in layers[-1] if wrong})
        assert row['bad_terminal_states']==bad and bad and not (set(bad)&live)
        maximum=max(ranks[s] for s in bad)
        assert maximum==row['maximum_bad_terminal_rank']==(32 if period==2 else 18)
        assert row['forcing_radius']==18+maximum==(50 if period==2 else 36)
        summary.update(maximum_bad_terminal_rank=maximum,forcing_radius=18+maximum,
                       complete_bad_states_after_head=len(bad),stationary_live_grammar_verified=True)
    else:
        assert len(live)==42 and len(live_edges)==48
        assert all(w[0]!=w[1] for _,_,w in live_edges)
        path=row['nonstationary_ray_path'];start=row['ray_cycle_start']
        assert path and type(start) is int and 0<=start<len(path)
        assert path[0][0] in row['starts'] and row['finite_center_for_ray_asserted'] is False
        for j,(source,target,word) in enumerate(path):
            assert (target,tuple(word)) in outgoing[source] and source in live and target in live
            if j:assert source==path[j-1][1]
        assert path[-1][1]==path[start][0]
        summary.update(nonstationary_necessary_ray_verified=True,ray_prefix_pairs=start,
                       ray_period_pairs=len(path)-start)
    local.cache_clear()
    return summary


def verify(data,bindings=True):
    if bindings:
        assert data['checkpoint']==CHECKPOINT and data['checkpoint_sha256']==CHECKPOINT_SHA
        assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest()==CHECKPOINT_SHA
        assert data['preserved_non_overview_bindings']==preserve(json.loads((ROOT/CHECKPOINT).read_text()))==1351
        assert set(data['source_hashes'])==BOUND_FILES
        for name,digest in data['source_hashes'].items():assert sha256((ROOT/name).read_bytes()).hexdigest()==digest,name
    assert data['schema']=='compatible-temporal-heads-v1'
    assert data['base122_endpoint_prefix_return_forcing']=={'2':50,'3':36}
    for key in ('base122_coordinatewise_period_two_or_three_limit_is_stationary',
                'base122_such_limits_reduce_to_raw_core_persistence',
                'base26_nonstationary_period_two_necessary_ray_exists'):assert data[key] is True
    for key in ('all_temporal_periods_classified','base122_eventual_head_avoidance_excluded',
                'finite_center_realization_of_necessary_rays_asserted',
                'infinite_finite_Q_seed_asserted','ordinary_lychrel_existence_asserted'):assert data[key] is False
    assert [(row['base'],row['period']) for row in data['graphs']]==[(122,2),(122,3),(26,2)]
    summaries=[verify_graph(row) for row in data['graphs']]
    return {'status':'compatible_temporal_heads_independently_verified','graphs':summaries,
            'all_edges_and_reachability_checked':True,'dead_rank_recurrences_checked':True,
            'imports_producer_arithmetic':False,'all_width_consequences_are_written_proofs':True,
            'infinite_finite_Q_seed_asserted':False,'ordinary_lychrel_existence_asserted':False}


def main():
    filename='results/compatible_temporal_heads_certificate.json.gz'
    data=json.loads(gzip.decompress((ROOT/filename).read_bytes()))
    report=verify(data)
    report.update(certificate=filename,certificate_sha256=sha256((ROOT/filename).read_bytes()).hexdigest(),
                  checkpoint=CHECKPOINT,checkpoint_sha256=CHECKPOINT_SHA,preserved_non_overview_bindings=1351)
    (ROOT/'results/compatible_temporal_heads_validation.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__=='__main__':main()
