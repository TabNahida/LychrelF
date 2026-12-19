"""Independent delayed inverse and forward-column reconstruction of the region."""
from collections import Counter, defaultdict, deque
from functools import lru_cache
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from scripts.validate_base122_center_images import I, walk
from scripts.validate_base122_image_depths import consume
from scripts.validate_base122_recurrent_centers import ROOTS, columns, output_paths, freeze
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT='results/entry_checkpoint_verification.json'
CHECKPOINT_SHA='c4ef5fce7d7a50c4eea17a3922cbeb9cc162b4e0a29446c228b8e4ade7b4f979'
CERTIFICATE='results/base122_ancestral_region_certificate.json.gz'
FILES={CHECKPOINT,'lychrelf/base122_ancestral_region.py','scripts/certify_base122_ancestral_region.py',
       'scripts/validate_base122_ancestral_region.py','tests/test_base122_ancestral_region.py',
       'docs/base122-ancestral-region.md','lychrelf/base122_center_images.py',
       'lychrelf/base122_image_depths.py','lychrelf/base122_recurrent_centers.py',
       'lychrelf/stationary_plateau_buffers.py','scripts/validate_base122_center_images.py',
       'scripts/validate_base122_image_depths.py','scripts/validate_base122_recurrent_centers.py',
       'scripts/validate_binary_guarded_returns.py','scripts/validate_binary_flexible_returns.py',
       *(f'results/{package}{suffix}' for package in
         ('base122_rank_zero','base122_image_depths','base122_padding_rank')
         for suffix in ('_certificate.json.gz','_validation.json')),
       'docs/base122-rank-zero.md','docs/base122-image-depths.md','docs/base122-padding-rank.md'}


def read(name):
    raw=(ROOT/name).read_bytes()
    return json.loads(gzip.decompress(raw) if name.endswith('.gz') else raw)


def digest(name):return sha256((ROOT/name).read_bytes()).hexdigest()


@lru_cache(maxsize=131072)
def prefix_front(word,depth):
    if not word:return frozenset((None,)*depth+(q,) for q in I)
    return consume(prefix_front(word[:-1],depth),word[-1:])


def admissible(word,depth):
    # Deliberately do not apply the producer's saturation shortcut.
    return bool(prefix_front(tuple(word),depth))


def tarjan(size,edges):
    """Iterative Tarjan, independent of the producer's Kosaraju traversal."""
    out=[set() for _ in range(size)]
    for a,b in edges:out[a].add(b)
    number={};low={};pending=[];active=set();components=[]
    for start in range(size):
        if start in number:continue
        number[start]=low[start]=len(number);pending.append(start);active.add(start)
        frames=[(start,iter(sorted(out[start])),None)]
        while frames:
            v,successors,parent=frames[-1]
            w=next(successors,None)
            if w is None:
                frames.pop()
                if parent is not None:low[parent]=min(low[parent],low[v])
                if low[v]==number[v]:
                    part=[]
                    while True:
                        q=pending.pop();active.remove(q);part.append(q)
                        if q==v:break
                    if len(part)>1 or v in out[v]:components.append(tuple(sorted(part)))
            elif w not in number:
                number[w]=low[w]=len(number);pending.append(w);active.add(w)
                frames.append((w,iter(sorted(out[w])),v))
            elif w in active:low[v]=min(low[v],number[w])
    return tuple(sorted(components))


def prune(vertices,edges):
    out={i:set() for i in vertices};incoming={i:set() for i in vertices}
    for a,b in edges:out[a].add(b);incoming[b].add(a)
    remaining={i:len(out[i]) for i in vertices};ranks={};queue=deque(i for i in vertices if not remaining[i])
    while queue:
        v=queue.popleft();ranks[v]=max([0]+[1+ranks[j] for j in out[v]])
        for p in incoming[v]:
            remaining[p]-=1
            if remaining[p]==0:queue.append(p)
    return set(vertices)-set(ranks),ranks


def graph_analysis(size,edges):
    edges=set(edges);plain={(a,b) for a,b,k in edges};components=tarjan(size,plain)
    recurrent={i for part in components for i in part};live,_=prune(set(range(size)),plain)
    out=defaultdict(set);incoming=defaultdict(set)
    for a,b in plain:
        if a in live and b in live:out[a].add(b);incoming[b].add(a)
    rank={i:0 for i in recurrent};todo={i:len(out[i]-recurrent) for i in live-recurrent}
    queue=deque(i for i in todo if todo[i]==0)
    while queue:
        v=queue.popleft();rank[v]=1+max(rank[j] for j in out[v])
        for p in incoming[v]:
            if p in todo:
                todo[p]-=1
                if todo[p]==0:queue.append(p)
    assert set(rank)==live
    bounds=[]
    for branch in (0,1):
        selected={(a,b) for a,b,k in edges if k==branch and a in recurrent and b in recurrent}
        survivors,ranks=prune(recurrent,selected);assert not survivors
        bounds.append({'branch':branch,'ranks':sorted(ranks.items()),'maximum':max(ranks.values(),default=0)})
    return {'vertices':size,'edges':len(edges),'cyclic_components':components,
            'recurrent_vertices':len(recurrent),'recurrent_edges':sum(a in recurrent and b in recurrent for a,b,k in edges),
            'infinite_path_vertices':sorted(live),'entry_ranks':sorted(rank.items()),
            'maximum_entry_maps':max(rank.values(),default=0),'branch_bounds':bounds}


def verify_stage(stage,endpoints,size):
    depth=stage['ancestry_depth']
    retained=[i for i,r in enumerate(endpoints) if admissible(r[3],depth) and admissible(r[4],depth)]
    assert stage['retained_endpoint_indices']==retained
    edges=sorted({endpoints[i][:3] for i in retained})
    assert freeze(stage['edges'])==tuple(edges)
    summary=graph_analysis(size,edges)
    assert stage['analysis']==json.loads(json.dumps(summary))
    return summary


def rebuild_graph(row,words,permitted=None):
    assert freeze(row['words'])==tuple(words)
    lookup={w:i for i,w in enumerate(words)};records=set();expanded=set()
    for i,word in enumerate(words):
        for branch,root in enumerate(ROOTS):
            queue=deque((word,v,q) for v,q in output_paths(word,root)[-1])
            while queue:
                source,output,state=queue.popleft()
                if permitted is not None and output[:2] not in permitted:continue
                if not walk(I,source) or not walk(I,output):continue
                found=next((lookup[output[:k]] for k in (2,3) if output[:k] in lookup),None)
                if found is not None:
                    records.add((i,found,branch,source,output,state));continue
                if permitted is None:continue
                assert len(source)==2
                expanded.add((i,branch,source,output,state))
                for s in range(243):
                    queue.extend((source+(s,),output+(t,),q) for t,q in columns(state,s))
    endpoints=sorted(records)
    assert freeze(row['labelled_endpoints'])==tuple(endpoints)
    assert freeze(row['expanded_paths'])==tuple(sorted(expanded))
    assert [stage['ancestry_depth'] for stage in row['stages']]==list(range(4))
    summaries=[verify_stage(stage,endpoints,len(words)) for stage in row['stages']]
    return summaries


def verify_claims(data):
    assert data['schema']=='base122-ancestral-region-v1' and data['base']==122
    for name,value in {'minimum_initial_width':8,'first_region_entry_bound':20,'total_entry_bound':25,
                       'eventual_two_pair_vertices':9260,'eventual_adaptive_vertices':16350}.items():
        assert data[name]==value
    assert data['fixed_prefix_ancestry_saturates_at_pair_length'] is True
    for name in ('finite_center_acceptance_inferred','all_width_termination_asserted','ordinary_lychrel_existence_asserted'):
        assert data[name] is False


def validate(data,bindings=True):
    verify_claims(data)
    if bindings:
        assert data['checkpoint']==CHECKPOINT and data['checkpoint_sha256']==digest(CHECKPOINT)==CHECKPOINT_SHA
        assert preserve(read(CHECKPOINT))==data['preserved_non_overview_bindings']==3350
        assert set(data['source_hashes'])==FILES
        for name,value in data['source_hashes'].items():assert digest(name)==value,name
    previous=read('results/base122_rank_zero_certificate.json.gz')['refined_graph']
    controls=[];endpoints=freeze(previous['labelled_endpoints'])
    for depth,row in enumerate(data['coarse_ancestry_control']):
        assert row['ancestry_depth']==depth
        selected=[i for i,r in enumerate(endpoints) if admissible(r[3],depth) and admissible(r[4],depth)]
        edges={endpoints[i][:3] for i in selected}
        expected={'ancestry_depth':depth,'retained_endpoint_indices':selected,'edges':len(edges),
                  'cyclic_components':tarjan(len(previous['words']),((a,b) for a,b,k in edges))}
        assert row==json.loads(json.dumps(expected));controls.append([len(selected),len(edges)])
    assert len(controls)==5 and controls==[[3510,1247]]+[[3498,1243]]*4
    classes=[tuple(previous['words'][i]) for c in previous['cyclic_components'] for i in c]
    words=sorted({w if len(w)==2 else w+(s,) for w in classes
                  for s in (range(243) if len(w)==1 else (None,))
                  if len(w)==2 or walk(I,w+(s,))})
    second=rebuild_graph(data['two_pair_graph'],words)
    assert [s['recurrent_vertices'] for s in second]==[9268]*4
    assert [s['edges'] for s in second]==[24538,24524,24520,24520]
    assert len(second[0]['cyclic_components'])==1
    pairs={words[i] for i in second[0]['cyclic_components'][0]}
    counts=Counter(w[0] for w in pairs);selected={w for w in pairs if counts[w[0]]<=20}
    assert tuple(data['refined_first_symbols'])==tuple(sorted({w[0] for w in selected}))==(121,126,134,149,164,224,233)
    assert freeze(data['refined_two_pair_words'])==tuple(sorted(selected)) and len(selected)==71
    adapted=sorted((pairs-selected)|{w+(s,) for w in selected for s in range(243) if walk(I,w+(s,))})
    third=rebuild_graph(data['adaptive_graph'],adapted,pairs)
    assert [s['recurrent_vertices'] for s in third]==[16355,16350,16350,16350]
    assert [s['edges'] for s in third]==[38584,38536,38536,38536]
    assert [s['maximum_entry_maps'] for s in third]==[2]*4
    recurrent=third[-1]['cyclic_components'][0];projection={adapted[i][:2] for i in recurrent}
    removed=sorted(pairs-projection)
    assert freeze(data['excluded_two_pair_words_after_adaptation'])==tuple(removed)
    assert removed==[(126,116),(175,69),(211,117),(223,219),(223,223),(223,227),(223,231),(233,225)]
    assert len(projection)==9260 and len(recurrent)==16350
    return {'status':'base122_ancestral_region_independently_verified',
            'coarse_filter_endpoint_edge_counts':controls,
            'two_pair_vertices':len(words),'two_pair_recurrent_vertices':9268,
            'two_pair_entry_maps':second[0]['maximum_entry_maps'],
            'adaptive_vertices':len(adapted),'adaptive_endpoints':len(data['adaptive_graph']['labelled_endpoints']),
            'adaptive_expansions':len(data['adaptive_graph']['expanded_paths']),
            'adaptive_filtered_endpoints':len(data['adaptive_graph']['stages'][-1]['retained_endpoint_indices']),
            'adaptive_filtered_edges':third[-1]['edges'],'adaptive_recurrent_vertices':16350,
            'adaptive_recurrent_edges':third[-1]['recurrent_edges'],
            'adaptive_infinite_path_vertices':len(third[-1]['infinite_path_vertices']),
            'adaptive_entry_maps':2,'total_entry_bound':25,'eventual_two_pair_vertices':9260,
            'eventual_branch_bounds':[s['maximum'] for s in third[-1]['branch_bounds']],
            'new_producer_arithmetic_imported':False,'finite_center_acceptance_inferred':False,
            'all_width_termination_asserted':False,'ordinary_lychrel_existence_asserted':False}


def main():
    report=validate(read(CERTIFICATE));report.update(certificate=CERTIFICATE,certificate_sha256=digest(CERTIFICATE),
        checkpoint=CHECKPOINT,checkpoint_sha256=CHECKPOINT_SHA,preserved_non_overview_bindings=3350)
    (ROOT/'results/base122_ancestral_region_validation.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__=='__main__':main()
