"""Rebuild rank-zero quotients with independent forward and inverse columns."""
from collections import deque
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_base122_center_images import I, walk, closes
from scripts.validate_base122_recurrent_centers import (
    ROOTS, columns, output_paths, sink_pruning, cyclic_components,
    verify_layers, verify_quotient, freeze, digits, radial, literal_step,
)
from scripts.validate_binary_guarded_returns import preserve
CHECKPOINT = 'results/ancestry_checkpoint_verification.json'
CHECKPOINT_SHA = '0d8aa378323b3cd5f47762c8a2a0854c0653da2178a663cf9d7feb7c6ea40aed'
CERTIFICATE = 'results/base122_rank_zero_certificate.json.gz'
FILES = {CHECKPOINT, 'lychrelf/base122_rank_zero.py', 'scripts/certify_base122_rank_zero.py',
         'scripts/validate_base122_rank_zero.py', 'tests/test_base122_rank_zero.py',
         'docs/base122-rank-zero.md', 'lychrelf/base122_center_images.py',
         'lychrelf/base122_recurrent_centers.py', 'lychrelf/stationary_plateau_buffers.py',
         'scripts/validate_base122_center_images.py', 'scripts/validate_base122_recurrent_centers.py',
         'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py',
         'results/base122_recurrent_centers_certificate.json.gz',
         'results/base122_padding_rank_certificate.json.gz',
         'results/base122_padding_rank_validation.json',
         'docs/base122-padding-rank.md', 'docs/base122-recurrent-centers.md'}


def digest(path): return sha256(Path(path).read_bytes()).hexdigest()


def rebuild(row, live, refine):
    words = sorted(p+(s,) for n in range(1,5) for p in live[n-1] for s in range(243)
                   if p+(s,) not in live[n] and walk(I,p+(s,)))
    if refine:
        words = sorted([w for w in words if w not in ((158,), (159,))] +
                       [w+(s,) for w in ((158,), (159,)) for s in range(243) if walk(I,w+(s,))])
    assert freeze(row['words']) == tuple(words)
    assert freeze(row['image_frontiers']) == tuple(tuple(sorted(walk(I,w))) for w in words)
    assert row['refine_two_symbols'] is refine
    lookup = {word: i for i,word in enumerate(words)}
    endpoints, expansions = set(), set()
    for i, word in enumerate(words):
        for branch, root in enumerate(ROOTS):
            queue = deque((word, output, state) for output,state in output_paths(word,root)[-1])
            while queue:
                source, output, state = queue.popleft()
                if not walk(I,source) or not walk(I,output): continue
                destination = next((lookup[output[:n]] for n in range(1,len(output)+1)
                                    if output[:n] in lookup),None)
                if destination is not None:
                    endpoints.add((i,destination,branch,source,output,state)); continue
                assert len(source)<4
                expansions.add((i,branch,source,output,state))
                for symbol in range(243):
                    for emitted, following in columns(state,symbol):
                        queue.append((source+(symbol,),output+(emitted,),following))
    assert freeze(row['labelled_endpoints']) == tuple(sorted(endpoints))
    assert freeze(row['expanded_prefix_paths']) == tuple(sorted(expansions))
    edges = {r[:3] for r in endpoints}
    assert freeze(row['edges']) == tuple(sorted(edges))
    vertices = set(range(len(words))); plain = {(a,b) for a,b,_ in edges}
    components = cyclic_components(vertices,plain)
    assert freeze(row['cyclic_components']) == components
    cyclic = {i for component in components for i in component}
    survivors,_ = sink_pruning(vertices,plain)
    assert row['infinite_path_vertices'] == sorted(survivors)
    entry = {i:0 for i in cyclic}
    while set(entry) != survivors:
        additions = {i:1+max(entry[b] for a,b in plain if a==i and b in survivors)
                     for i in survivors-set(entry)
                     if all(b in entry for a,b in plain if a==i and b in survivors)}
        assert additions, 'a noncyclic survivor has not been ranked'
        entry.update(additions)
    assert freeze(row['entry_ranks']) == tuple(sorted(entry.items()))
    assert row['maximum_first_entry_maps'] == max(entry.values())
    bounds = []
    for scope, chosen in (('all',vertices),('cyclic',cyclic)):
        for branch in (0,1):
            selected = {(a,b) for a,b,k in edges if k==branch and a in chosen and b in chosen}
            cycles = cyclic_components(chosen,selected)
            remaining,ranks = sink_pruning(chosen,selected)
            assert bool(cycles)==bool(remaining)
            if cycles: ranks={}
            bounds.append({'scope':scope,'branch':branch,'cyclic_components':cycles,
                           'ranks':sorted(ranks.items()),'maximum':max(ranks.values()) if ranks else None})
    assert row['branch_bounds'] == json.loads(json.dumps(bounds))
    expected = [{'word':w,'frontier':sorted(walk(I,w))} for w in sorted(live[4])]
    assert row['narrow_live_image_frontiers'] == json.loads(json.dumps(expected))
    assert [r['word'] for r in expected if r['frontier']] == [(199,109,129,116)]
    return {'vertices':len(words),'labelled_endpoints':len(endpoints),'edges':len(edges),
            'expansions':len(expansions),'cyclic_components':len(components),
            'cyclic_vertices':len(cyclic),'infinite_path_vertices':len(survivors),
            'maximum_first_entry_maps':max(entry.values()),
            'branch_maxima':[r['maximum'] for r in bounds]}, words, cyclic


def check_trace(rows, words, component):
    assert len(rows)==9
    current=digits(31485955726213815,8)
    for t,row in enumerate(rows):
        state=(sum(d*122**i for i,d in enumerate(current)),len(current))
        assert row['time']==t and row['state']==list(state)
        pairs=radial(current)
        middle=current[len(current)//2] if len(current)%2 else None
        assert row['radial']==[list(pairs),middle]
        assert any(closes(q,middle) for q in walk(I,pairs))
        assert row['belongs_to_L'] is True
        assert any(tuple(pairs[:len(words[i])])==words[i] for i in component)
        narrow=literal_step(current,True); broad=literal_step(current)
        assert broad is not None
        assert row['next_branch']==(1 if narrow is not None else 0)
        assert row['next_branch']==(1 if t<7 else 0)
        current=broad


def validate(data, bindings=True):
    if bindings:
        assert digest(ROOT/CHECKPOINT)==data['checkpoint_sha256']==CHECKPOINT_SHA
        assert data['checkpoint']==CHECKPOINT
        assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==data['preserved_non_overview_bindings']==3292
        assert set(data['source_hashes'])==FILES
        for name,expected in data['source_hashes'].items(): assert digest(ROOT/name)==expected,name
    assert data['schema']=='base122-rank-zero-v1' and data['base']==122
    frozen=json.loads(gzip.decompress((ROOT/'results/base122_recurrent_centers_certificate.json.gz').read_bytes()))
    live,_=verify_layers(frozen['prefix_layers'])
    verify_quotient(frozen['dead_prefix_quotient'],live)
    coarse,_,_=rebuild(data['coarse_graph'],live,False)
    refined,words,component=rebuild(data['refined_graph'],live,True)
    assert coarse=={'vertices':492,'labelled_endpoints':2034,'edges':725,'expansions':2,
                    'cyclic_components':1,'cyclic_vertices':159,'infinite_path_vertices':474,
                    'maximum_first_entry_maps':20,'branch_maxima':[None,26,None,7]}
    assert refined=={'vertices':738,'labelled_endpoints':3510,'edges':1247,'expansions':6,
                     'cyclic_components':1,'cyclic_vertices':404,'infinite_path_vertices':720,
                     'maximum_first_entry_maps':20,'branch_maxima':[10,26,10,7]}
    one=set().union(*(set(range(a,b+1)) for a,b in
                    ((121,147),(149,157),(160,177),(182,193),(195,198),(200,207),(210,233))))
    expected={(s,) for s in one}|{(158,s) for s in range(45,169)}|{(159,s) for s in range(47,170)}|{(199,s) for s in range(154,209)}
    assert {words[i] for i in component}==expected
    check_trace(data['sharp_seven_narrow_trace'],words,component)
    for field,value in {'minimum_width_for_projection':8,
                        'infinite_rank_zero_eventual_component_vertices':404,
                        'infinite_rank_zero_component_entry_maps':20,
                        'eventual_maximum_consecutive_narrow_maps':7,
                        'eventual_maximum_consecutive_broad_only_maps':10}.items(): assert data[field]==value
    for field in ('graph_paths_asserted_realizable','all_width_termination_asserted','ordinary_lychrel_existence_asserted'):
        assert data[field] is False
    return {'status':'base122_rank_zero_independently_verified','coarse_graph':coarse,'refined_graph':refined,
            'sharp_seven_narrow_literal_trace_verified':True,'new_producer_arithmetic_imported':False,
            'necessary_prefix_quotient_only':True,'all_width_termination_asserted':False,
            'ordinary_lychrel_existence_asserted':False}


def main():
    data=json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()));report=validate(data)
    report.update(certificate=CERTIFICATE,certificate_sha256=digest(ROOT/CERTIFICATE),
                  checkpoint=CHECKPOINT,checkpoint_sha256=CHECKPOINT_SHA,preserved_non_overview_bindings=3292)
    (ROOT/'results/base122_rank_zero_validation.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__=='__main__': main()
