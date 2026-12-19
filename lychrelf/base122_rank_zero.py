"""Finite adaptive prefix quotients for broad rank-zero base-122 orbits.

Unclosed carry paths are necessary conditions; no infinite realization is
inferred from a cyclic component of the quotient.
"""
from collections import defaultdict
import gzip
import json
from pathlib import Path

from .base122_center_images import frontier, walk, accepts
from .base122_recurrent_centers import BROAD, P, local, paths, cyclic_components, realize, radial, step

ROOT = Path(__file__).resolve().parents[1]


def frozen_narrow():
    return json.loads(gzip.decompress((ROOT/'results/base122_recurrent_centers_certificate.json.gz').read_bytes()))


def graph(refine=True):
    frozen = frozen_narrow()
    live = {row['depth']: {tuple(w) for w in row['live_vertices']}
            for row in frozen['prefix_layers'][:4]}
    words = [tuple(w) for w in frozen['dead_prefix_quotient']['words'] if walk(frontier(), w)]
    if refine:
        words = sorted({w for w in words if w not in ((158,), (159,))} |
                       {w+(s,) for w in ((158,), (159,)) for s in range(243)
                        if walk(frontier(), w+(s,))})
    index = {w: i for i, w in enumerate(words)}
    records, expansions = set(), set()
    for i, word in enumerate(words):
        for branch in (0, 1):
            pending = [(word, v, q) for v, q in paths(word, BROAD[branch])[-1]]
            while pending:
                source, output, q = pending.pop()
                if not walk(frontier(), source) or not walk(frontier(), output):
                    continue
                target = next((output[:k] for k in range(1, len(output)+1)
                               if output[:k] in index), None)
                if target is not None:
                    records.add((i, index[target], branch, source, output, q))
                    continue
                assert len(source) < 4, 'adaptive prefix classification did not close'
                expansions.add((i, branch, source, output, q))
                pending.extend((source+(s,), output+(t,), r) for s in range(243)
                               for t, r in local(q, s))
    edges = sorted({row[:3] for row in records})
    components = cyclic_components((a, b) for a, b, _ in edges)
    cyclic = {i for component in components for i in component}
    incoming, outgoing = defaultdict(set), defaultdict(set)
    for a, b, _ in edges:
        incoming[b].add(a); outgoing[a].add(b)
    live_vertices = set(cyclic)
    while True:
        extended = live_vertices | {a for b in live_vertices for a in incoming[b]}
        if extended == live_vertices: break
        live_vertices = extended
    entry = {}
    def entry_rank(i):
        if i in cyclic: return 0
        if i not in entry:
            entry[i] = 1+max(entry_rank(j) for j in outgoing[i] if j in live_vertices)
        return entry[i]
    for i in live_vertices: entry_rank(i)
    branch_bounds = []
    for scope, vertices in (('all', set(range(len(words)))), ('cyclic', cyclic)):
        for branch in (0, 1):
            branch_edges = {(a, b) for a, b, k in edges if k == branch and a in vertices and b in vertices}
            cycles = cyclic_components(branch_edges)
            ranks = {}
            if not cycles:
                direct = defaultdict(set)
                for a, b in branch_edges: direct[a].add(b)
                def rank(i):
                    if i not in ranks: ranks[i] = max([0]+[1+rank(j) for j in direct[i]])
                    return ranks[i]
                for i in vertices: rank(i)
            branch_bounds.append({'scope': scope, 'branch': branch,
                                  'cyclic_components': cycles,
                                  'ranks': sorted(ranks.items()),
                                  'maximum': max(ranks.values()) if ranks else None})
    return {'refine_two_symbols': refine, 'words': words,
            'image_frontiers': [sorted(walk(frontier(), w)) for w in words],
            'labelled_endpoints': sorted(records), 'expanded_prefix_paths': sorted(expansions),
            'edges': edges, 'cyclic_components': components,
            'infinite_path_vertices': sorted(live_vertices),
            'entry_ranks': sorted((i, entry_rank(i)) for i in live_vertices),
            'maximum_first_entry_maps': max(entry.values()), 'branch_bounds': branch_bounds,
            'narrow_live_image_frontiers': [
                {'word': w, 'frontier': sorted(walk(frontier(), w))} for w in sorted(live[4])]}


def sharp_trace():
    current = realize((199, 154, 67, 121)); result = []
    for time in range(9):
        pairs, middle = radial(*current)
        narrow = step(*current, narrow=True)
        broad = step(*current)
        result.append({'time': time, 'state': current, 'radial': (pairs, middle),
                       'belongs_to_L': accepts(pairs, middle),
                       'next_branch': None if broad is None else int(narrow is not None)})
        assert broad is not None
        current = broad
    return result


def build():
    return {'schema': 'base122-rank-zero-v1', 'base': 122,
            'coarse_graph': graph(False), 'refined_graph': graph(True),
            'sharp_seven_narrow_trace': sharp_trace(),
            'minimum_width_for_projection': 8,
            'infinite_rank_zero_eventual_component_vertices': 404,
            'infinite_rank_zero_component_entry_maps': 20,
            'eventual_maximum_consecutive_narrow_maps': 7,
            'eventual_maximum_consecutive_broad_only_maps': 10,
            'graph_paths_asserted_realizable': False,
            'all_width_termination_asserted': False,
            'ordinary_lychrel_existence_asserted': False}
