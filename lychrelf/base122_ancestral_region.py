"""Spatial refinement with delayed ancestry filters for base-122 centers.

Every graph is a necessary exterior relation. No central closure is inferred.
"""
from collections import Counter, defaultdict, deque
from functools import lru_cache
import gzip
import json
from pathlib import Path

from .base122_center_images import frontier, walk
from .base122_image_depths import propagate
from .base122_recurrent_centers import BROAD, local, paths, cyclic_components

ROOT = Path(__file__).resolve().parents[1]
SPARSE_HEADS = (121, 126, 134, 149, 164, 224, 233)


def frozen():
    return json.loads(gzip.decompress((ROOT/'results/base122_rank_zero_certificate.json.gz').read_bytes()))['refined_graph']


@lru_cache(maxsize=131072)
def image_front(word, depth):
    """Necessary prefix frontier of Fhat^depth(L), keeping every layer delay."""
    if not word:
        return frozenset((None,)*depth+(q,) for q in frontier())
    return propagate(image_front(word[:-1], depth), word[-1:])


def allowed(word, depth):
    if type(depth) is not int or depth < 0:
        raise ValueError('nonnegative ancestry depth required')
    # At most len(word) initially untouched inverse layers can consume anything.
    return bool(image_front(tuple(word), min(depth, len(word))))


def analysis(size, edges):
    plain = {(a,b) for a,b,_ in edges}
    components = cyclic_components(plain)
    recurrent = {i for c in components for i in c}
    incoming, outgoing = defaultdict(set), defaultdict(set)
    for a,b in plain:
        incoming[b].add(a); outgoing[a].add(b)
    live = set(recurrent); queue = deque(recurrent)
    while queue:
        for a in incoming[queue.popleft()]-live:
            live.add(a); queue.append(a)
    @lru_cache(None)
    def entry(i):
        return 0 if i in recurrent else 1+max(entry(j) for j in outgoing[i] if j in live)
    bounds = []
    for branch in (0,1):
        branch_edges = {(a,b) for a,b,k in edges if k == branch and a in recurrent and b in recurrent}
        assert not cyclic_components(branch_edges)
        out = defaultdict(set)
        for a,b in branch_edges: out[a].add(b)
        @lru_cache(None)
        def rank(i): return max([0]+[1+rank(j) for j in out[i]])
        ranks = sorted((i,rank(i)) for i in recurrent)
        bounds.append({'branch':branch,'ranks':ranks,'maximum':max((r for _,r in ranks),default=0)})
    return {'vertices':size,'edges':len(edges),'cyclic_components':components,
            'recurrent_vertices':len(recurrent),'recurrent_edges':sum(a in recurrent and b in recurrent for a,b,k in edges),
            'infinite_path_vertices':sorted(live),'entry_ranks':sorted((i,entry(i)) for i in live),
            'maximum_entry_maps':max((entry(i) for i in live),default=0),'branch_bounds':bounds}


def build_graph(words, permitted_pairs=None):
    lookup = {w:i for i,w in enumerate(words)}
    records, expansions = set(), set()
    for i,word in enumerate(words):
        for branch in (0,1):
            pending = [(word,v,q) for v,q in paths(word,BROAD[branch])[-1]]
            while pending:
                source,output,state = pending.pop()
                if permitted_pairs is not None and output[:2] not in permitted_pairs: continue
                if not walk(frontier(),source) or not walk(frontier(),output): continue
                destination = next((lookup[output[:k]] for k in (2,3) if output[:k] in lookup),None)
                if destination is not None:
                    records.add((i,destination,branch,source,output,state)); continue
                if permitted_pairs is None: continue
                assert len(source) == 2
                expansions.add((i,branch,source,output,state))
                pending.extend((source+(s,),output+(t,),q) for s in range(243) for t,q in local(state,s))
    endpoints = sorted(records)
    stages = []
    for depth in range(4):
        retained = [i for i,r in enumerate(endpoints) if allowed(r[3],depth) and allowed(r[4],depth)]
        edges = sorted({endpoints[i][:3] for i in retained})
        stages.append({'ancestry_depth':depth,'retained_endpoint_indices':retained,
                       'edges':edges,'analysis':analysis(len(words),edges)})
    return {'words':words,'labelled_endpoints':endpoints,'expanded_paths':sorted(expansions),'stages':stages}


def coarse_ancestry_control(row):
    endpoints = row['labelled_endpoints']; result = []
    for depth in range(5):
        selected = [i for i,r in enumerate(endpoints) if allowed(tuple(r[3]),depth) and allowed(tuple(r[4]),depth)]
        edges = {tuple(endpoints[i][:3]) for i in selected}
        components = cyclic_components((a,b) for a,b,k in edges)
        result.append({'ancestry_depth':depth,'retained_endpoint_indices':selected,
                       'edges':len(edges),'cyclic_components':components})
    return result


def build():
    previous = frozen(); classes = [tuple(previous['words'][i]) for c in previous['cyclic_components'] for i in c]
    words = sorted({w if len(w)==2 else w+(s,) for w in classes
                    for s in (range(243) if len(w)==1 else (None,))
                    if len(w)==2 or walk(frontier(),w+(s,))})
    second = build_graph(words)
    component = second['stages'][0]['analysis']['cyclic_components']
    assert len(component) == 1
    pairs = {words[i] for i in component[0]}
    counts = Counter(w[0] for w in pairs)
    selected = {w for w in pairs if counts[w[0]] <= 20}
    assert tuple(sorted({w[0] for w in selected})) == SPARSE_HEADS
    adaptive_words = sorted((pairs-selected)|{w+(s,) for w in selected for s in range(243) if walk(frontier(),w+(s,))})
    adaptive = build_graph(adaptive_words,pairs)
    recurrent = adaptive['stages'][-1]['analysis']['cyclic_components'][0]
    projected = {adaptive_words[i][:2] for i in recurrent}
    return {'schema':'base122-ancestral-region-v1','base':122,
            'coarse_ancestry_control':coarse_ancestry_control(previous),
            'two_pair_graph':second,'refined_first_symbols':SPARSE_HEADS,
            'refined_two_pair_words':sorted(selected),'adaptive_graph':adaptive,
            'excluded_two_pair_words_after_adaptation':sorted(pairs-projected),
            'minimum_initial_width':8,'first_region_entry_bound':20,'total_entry_bound':25,
            'eventual_two_pair_vertices':len(projected),
            'eventual_adaptive_vertices':len(recurrent),
            'fixed_prefix_ancestry_saturates_at_pair_length':True,
            'finite_center_acceptance_inferred':False,'all_width_termination_asserted':False,
            'ordinary_lychrel_existence_asserted':False}
