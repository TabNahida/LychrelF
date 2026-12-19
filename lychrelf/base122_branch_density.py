"""Strict branch-density constraints from finite exterior compatibility.

Integer potentials isolate extremal cycles. Complete spatial lifts show
that no actual eligible trajectory can follow tight edges indefinitely.
"""
from collections import defaultdict
from functools import lru_cache
import gzip
import json
from pathlib import Path

from .base122_ancestral_region import allowed
from .base122_recurrent_centers import BROAD, cyclic_components, paths

ROOT = Path(__file__).resolve().parents[1]


def recurrent_graph():
    saved = json.loads(gzip.decompress(
        (ROOT/'results/base122_ancestral_region_certificate.json.gz').read_bytes()))
    graph = saved['adaptive_graph']
    stage = graph['stages'][-1]
    indices = stage['analysis']['cyclic_components'][0]
    lookup = {v: i for i, v in enumerate(indices)}
    words = [tuple(graph['words'][v]) for v in indices]
    edges = sorted((lookup[a], lookup[b], k) for a, b, k in stage['edges']
                   if a in lookup and b in lookup)
    return indices, words, edges


def potential(size, edges, counted_branch):
    """Shortest-distance potential for the known candidate cycle mean 1/8."""
    values = [0]*size
    for _ in range(size):
        changed = False
        for a, b, branch in edges:
            value = values[a]+8*int(branch == counted_branch)-1
            if value < values[b]:
                values[b] = value
                changed = True
        if not changed:
            return values
    raise AssertionError('a negative cycle invalidates the candidate density')


def analysis(size, edges):
    plain = {(a, b) for a, b, _ in edges}
    components = cyclic_components(plain)
    assert len(components) <= 1
    recurrent = set(components[0]) if components else set()
    outgoing, incoming = defaultdict(set), defaultdict(set)
    for a, b in plain:
        outgoing[a].add(b)
        incoming[b].add(a)

    def ranks(direction, only_reaching=False, delete_recurrent=False):
        @lru_cache(None)
        def rank(v):
            if v in recurrent:
                return 0
            targets = [rank(w) for w in direction[v]
                       if not delete_recurrent or w not in recurrent]
            targets = [value for value in targets if value is not None]
            if not targets:
                return None if only_reaching else 0
            return 1+max(targets)
        return [(i, rank(i)) for i in range(size) if rank(i) is not None]

    outside = ranks(outgoing, delete_recurrent=True)
    entry = ranks(outgoing, only_reaching=True)
    departure = ranks(incoming, only_reaching=True)
    return {'cyclic_components': components,
            'outside_ranks': outside, 'entry_ranks': entry,
            'exit_ranks': departure,
            'outside_maximum': max((r for _, r in outside), default=0),
            'entry_maximum': max((r for _, r in entry), default=0),
            'exit_maximum': max((r for _, r in departure), default=0)}


def lift(heads, root_edges, root_lookup, depth):
    ancestry = 3 if depth == 3 else 1
    words = sorted(w+(s,) for w in heads for s in range(243)
                   if allowed(w+(s,), ancestry))
    lookup = {w: i for i, w in enumerate(words)}
    raw = sorted((i, branch, output, state)
                 for i, word in enumerate(words)
                 for branch in (0, 1)
                 for output, state in paths(word, BROAD[branch])[-1])
    retained, edges = [], set()
    for index, (i, branch, output, _) in enumerate(raw):
        target = lookup.get(output)
        if target is None:
            continue
        edge = (root_lookup[words[i][:2]], root_lookup[output[:2]], branch)
        if edge in root_edges:
            retained.append(index)
            edges.add((i, target, branch))
    edges = sorted(edges)
    return {'pair_depth': depth, 'ancestry_depth': ancestry, 'words': words,
            'complete_raw_endpoints': raw,
            'retained_endpoint_indices': retained, 'edges': edges,
            'analysis': analysis(len(words), edges)}


def build():
    indices, words, edges = recurrent_graph()
    root_lookup = {word: i for i, word in enumerate(words)}
    records = []
    for counted in (1, 0):
        values = potential(len(words), edges, counted)
        tight = [(a, b, k) for a, b, k in edges
                 if 8*int(k == counted)-1 == values[b]-values[a]]
        summary = analysis(len(words), tight)
        assert len(summary['cyclic_components']) == 1
        component = set(summary['cyclic_components'][0])
        heads = {words[i] for i in component}
        assert all(len(w) == 2 for w in heads)
        cycle_edges = {(a, b, k) for a, b, k in tight
                       if a in component and b in component}
        layers = []
        for depth in range(3, 7):
            layer = lift(heads, cycle_edges, root_lookup, depth)
            layers.append(layer)
            components = layer['analysis']['cyclic_components']
            if not components:
                break
            assert depth < 6
            heads = {layer['words'][i] for i in components[0]}
        bound = 0
        for row in reversed([summary]+[layer['analysis'] for layer in layers]):
            bound = max(row['outside_maximum'],
                        row['entry_maximum']+bound+row['exit_maximum']) \
                if row['cyclic_components'] else row['outside_maximum']
            row['complete_tight_run_bound'] = bound
        records.append({'counted_branch': counted, 'potential': values,
                        'potential_span': max(values)-min(values),
                        'tight_edges': tight, 'tight_analysis': summary,
                        'lifts': layers, 'maximum_tight_run': bound})
    assert [r['maximum_tight_run'] for r in records] == [84, 26]
    return {'schema': 'base122-branch-density-v1', 'base': 122,
            'frozen_recurrent_indices': indices, 'records': records,
            'minimum_initial_width': 8, 'window_start_time': 25,
            'minimum_width_for_spatial_argument': 12,
            'requires_exact_image_language_L': True, 'requires_rank_zero': True,
            'requires_all_window_vertices_in_recurrent_region': True,
            'requires_window_start_in_A3': True,
            'lower_narrow_density': [43, 340], 'upper_narrow_density': [47, 54],
            'lower_finite_window': '8*N1 >= T-10+floor(T/85)',
            'upper_finite_window': '8*N1 <= 7*T+7-floor(T/27)',
            'bounds_claimed_sharp': False,
            'finite_center_acceptance_inferred': False,
            'all_width_termination_asserted': False,
            'ordinary_lychrel_existence_asserted': False}
