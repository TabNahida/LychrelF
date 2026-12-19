"""Exact single-branch obstructions and finite hypothesis controls."""
from collections import defaultdict

from .base122_center_images import frontier, walk, accepts
from .base122_recurrent_centers import BROAD, local, paths, cyclic_components, radial, step


def broad_only_quotient():
    arcs, live, layers = {((), (), BROAD[0])}, {0: {()}}, []
    for depth in (1, 2):
        generated = {(u+(s,), v+(t,), q1) for u, v, q in arcs
                     for s in range(243) for t, q1 in local(q, s)}
        edges = {(u, v) for u, v, _ in generated}
        components = cyclic_components(edges)
        alive = {w for component in components for w in component}
        while True:
            extended = alive | {u for u, v in edges if v in alive}
            if extended == alive:
                break
            alive = extended
        arcs = {(u, v, q) for u, v, q in generated if u in alive and v in alive}
        live[depth] = alive
        layers.append({'depth': depth, 'generated_arcs': sorted(generated),
                       'cyclic_components': components, 'live_vertices': sorted(alive),
                       'retained_arcs': sorted(arcs)})
    assert not live[2]
    words = sorted(p+(s,) for depth in (1, 2) for p in live[depth-1]
                   for s in range(243) if p+(s,) not in live[depth]
                   and walk(frontier(), p+(s,)))
    index = {word: i for i, word in enumerate(words)}
    edges, endpoints = set(), []
    for i, word in enumerate(words):
        records = []
        for output, q in paths(word, BROAD[0])[-1]:
            image = sorted(walk(frontier(), output))
            records.append((output, q, image))
            if image:
                failed = next(output[:k] for k in range(1, len(output)+1)
                              if output[:k] not in live[k])
                edges.add((i, index[failed]))
        endpoints.append(records)
    direct, ranks, active = defaultdict(set), {}, set()
    for a, b in edges:
        direct[a].add(b)
    def rank(i):
        if i not in ranks:
            assert i not in active
            active.add(i)
            ranks[i] = max([0]+[1+rank(j) for j in direct[i]])
            active.remove(i)
        return ranks[i]
    for i in range(len(words)):
        rank(i)
    return {'layers': layers, 'words': words,
            'source_image_frontiers': [sorted(walk(frontier(), w)) for w in words],
            'complete_output_endpoints': endpoints, 'edges': sorted(edges),
            'ranks': [ranks[i] for i in range(len(words))],
            'maximum_run': max(ranks.values())}


def trace(source):
    result, current = [], source
    while True:
        pair, middle = radial(*current)
        following = step(*current)
        result.append({'state': current, 'pairs': pair, 'middle': middle,
                       'belongs_to_L': accepts(pair, middle),
                       'next_branch': None if following is None else
                           int(step(*current, narrow=True) is not None)})
        if following is None:
            return result
        assert len(result) <= 512, 'a capped trace cannot certify termination'
        current = following


def build():
    return {'schema': 'base122-branch-runs-v1', 'base': 122,
            'broad_only_quotient': broad_only_quotient(),
            'sharp_broad_only_trace': trace((69009787, 4)),
            'rank_zero_long_narrow_trace': trace((467020636721267015351, 10)),
            'rank_one_counterexample_trace': trace((467020636785735066895, 10)),
            'minimum_width_for_broad_only_bound': 4,
            'maximum_consecutive_broad_only_maps_on_L': 10,
            'maximum_consecutive_narrow_maps_on_L_rank_zero_width_at_least_eight': 26,
            'narrow_bound_26_actual_sharpness_asserted': False,
            'rank_zero_hypothesis_can_be_dropped': False,
            'all_broad_orbits_terminate_asserted': False,
            'ordinary_lychrel_existence_asserted': False}
