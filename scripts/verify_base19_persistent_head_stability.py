"""Exact finite spatial certificates for a persistent base-19 Q head."""
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.center_carry_summary import exterior_q, summary_from_digits

SCRIPT = 'scripts/verify_base19_persistent_head_stability.py'
PAPER = 'docs/base19-persistent-head-stability.md'
REPORT = 'results/base19_persistent_head_stability.json'
BASE = 19
SUMMARIES = ((0,0,0,0,0,0), (0,1,1,0,1,1), (1,0,0,1,0,0), (1,1,1,1,1,1))
TAILS = ((0,), (0,10), (1,18), (18,))
TARGET = (16,23,9)


def prune(graph):
    core = set(range(len(graph)))
    removed = []
    while True:
        dead = sorted(i for i in core if not (set(graph[i]) & core))
        if not dead:
            return sorted(core), removed
        removed.append(dead)
        core.difference_update(dead)


def build():
    assert tuple(summary_from_digits(t,BASE) for t in TAILS) == SUMMARIES
    initial = (23,24,25,26,27,32)
    six_edges = {x:sorted({2*x-23+r-18*int(x>=32) for r in (0,1)} & set(initial)) for x in initial}
    assert six_edges[26] == []
    five = tuple(x for x in initial if six_edges[x])
    assert five == (23,24,25,27,32)
    previous = [(16,x) for x in five]
    layers = []
    for p in range(2,6):
        nodes = sorted(previous if p == 2 else [word+(z,) for word in previous for z in range(37)])
        index = {word:i for i,word in enumerate(nodes)}
        graph = []
        for word in nodes:
            outputs = [exterior_q(word,sm,BASE) for sm in SUMMARIES]
            assert all(out.defined for out in outputs)
            graph.append(sorted({index[out.output_pairs] for out in outputs if out.output_pairs in index}))
        core, removed = prune(graph)
        live = set(core)
        induced = [[i,j] for i in core for j in graph[i] if j in live]
        target_prefixes = sorted({nodes[j][:3] for _,j in induced})
        layers.append({'radius':p, 'vertices':[list(w) for w in nodes], 'edges':graph,
            'survivor_indices':core, 'removed_by_round':removed,
            'vertex_count':len(nodes), 'edge_count':sum(map(len,graph)),
            'survivor_count':len(core), 'strict_pruning_rounds':len(removed),
            'survivor_edge_count':len(induced),
            'survivor_edge_target_three_prefixes':[list(w) for w in target_prefixes]})
        previous = [nodes[i] for i in core]
    assert [(r['vertex_count'],r['edge_count'],r['survivor_count'],r['strict_pruning_rounds']) for r in layers] == [
        (5,7,5,0),(185,270,55,5),(2035,3025,125,8),(4625,7290,2060,7)]
    assert layers[-1]['survivor_edge_target_three_prefixes'] == [list(TARGET)]
    return {'initial_six_second_pairs':initial,
            'initial_six_to_six_edges':{str(x):y for x,y in six_edges.items()},
            'retained_second_pairs':five,
            'constant_tail_summaries':[{'digits_low_first':t,'summary':s} for t,s in zip(TAILS,SUMMARIES)],
            'layers':layers}


def main():
    certificate = build()
    sources = (SCRIPT,PAPER,'lychrelf/center_carry_summary.py',
        'docs/critical-prefix-entry-languages.md','docs/center-carry-summary.md',
        'docs/odd-persistent-head-second-pair.md','docs/odd-summary-dwell-and-head-trap.md',
        'docs/auxiliary-growth-returns.md')
    report = {'status':'base19_persistent_head_stability_verified', 'base':19,
        'eventual_head_16_infinite_orbit_forces_stationary_three_pair_prefix':True,
        'every_survivor_radius5_edge_targets_stationary_three_pair_prefix':True,
        'all_widths_under_written_infinite_tail_hypothesis':True,
        'exact_individual_spatial_edges':True, 'arbitrary_temporal_paths_attained':False,
        'source_width_bounded_in_theorem':False,
        'normal_form_stationary_shell_and_infinitely_many_000000_center_visits':True,
        'normal_form_initial_source_asserted_to_have_stationary_shell':False,
        'finite_seed_infinite_Q_orbit_constructed':False,
        'arbitrary_Q_termination_proved':False, 'other_base_stationarity_asserted':False,
        'ordinary_Lychrel_existence_asserted':False,
        'certificate':certificate,
        'source_sha256':{p:sha256((ROOT/p).read_bytes()).hexdigest() for p in sources}}
    (ROOT/REPORT).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':report['status'], 'layers':[
        {k:r[k] for k in ('radius','vertex_count','edge_count','survivor_count','strict_pruning_rounds','survivor_edge_count')}
        for r in certificate['layers']]}))


if __name__ == '__main__':
    main()
