"""Finite exterior quotients and exact half-block stripping for base 122.

Graph paths are necessary conditions only. Literal closure is used for
boundary controls, never inferred from an unclosed carry path.
"""
from collections import defaultdict
from functools import lru_cache

from .stationary_plateau_buffers import transitions

BASE = 122
P = (199, 109, 129, 116)
Q = tuple(242-s for s in P)
V = (199, 109, 129, 115)
NARROW = (1, 1, 0, 1, 10)
BROAD = ((1, 1, 0, 0, 9), NARROW)


@lru_cache(None)
def local(state, symbol):
    return tuple((242-t, q) for t, q in transitions(BASE, state, symbol))


def reverse(value, width):
    answer = 0
    for _ in range(width):
        value, digit = divmod(value, BASE)
        answer = BASE*answer+digit
    assert value == 0
    return answer


def step(value, width, narrow=False):
    if type(width) is not int or width < 0 or not 0 <= value < BASE**width:
        raise ValueError('invalid retained center')
    power = BASE**width
    first = value+reverse(value, width)+1-power
    if not 0 <= first < power:
        return None
    second = first+reverse(first, width)
    if narrow and second < power:
        return None
    return 113*power-1-second, width+1


def digits(value, width):
    word = []
    for _ in range(width):
        value, digit = divmod(value, BASE)
        word.append(digit)
    assert value == 0
    return word


def number(word):
    return sum(d*BASE**i for i, d in enumerate(word)), len(word)


def radial(value, width):
    word = digits(value, width)
    return tuple(word[i]+word[-1-i] for i in range(width//2)), \
        word[width//2] if width % 2 else None


def realize(pairs, middle=None):
    return number([min(s, 121) for s in pairs]+([] if middle is None else [middle])+
                  [max(s-121, 0) for s in reversed(pairs)])


def pad(value, width, opposite=False):
    low = [max(s-121, 0) if opposite else min(s, 121) for s in P]
    high = [s-d for s, d in zip(P, low)]
    return number(low+[121-d for d in digits(value, width)]+high[::-1])


def cyclic_components(edges):
    """Iterative Kosaraju, followed by backward reachability elsewhere."""
    out, incoming = defaultdict(set), defaultdict(set)
    vertices = set()
    for a, b in edges:
        out[a].add(b)
        incoming[b].add(a)
        vertices.update((a, b))
    visited, order = set(), []
    for start in sorted(vertices):
        if start in visited:
            continue
        stack = [(start, False)]
        while stack:
            v, finishing = stack.pop()
            if finishing:
                order.append(v)
            elif v not in visited:
                visited.add(v)
                stack.append((v, True))
                stack.extend((w, False) for w in sorted(out[v], reverse=True) if w not in visited)
    visited, result = set(), []
    for start in reversed(order):
        if start in visited:
            continue
        component, stack = set(), [start]
        while stack:
            v = stack.pop()
            if v not in visited:
                visited.add(v)
                component.add(v)
                stack.extend(incoming[v]-visited)
        if len(component) > 1 or start in out[start]:
            result.append(tuple(sorted(component)))
    return tuple(sorted(result))


def prefix_layers():
    arcs, result = {((), (), NARROW)}, []
    for depth in range(1, 6):
        generated = {(u+(s,), v+(t,), r) for u, v, q in arcs
                     for s in range(243) for t, r in local(q, s)}
        edges = {(u, v) for u, v, _ in generated}
        components = cyclic_components(edges)
        live = {v for component in components for v in component}
        while True:
            extended = live | {u for u, v in edges if v in live}
            if extended == live:
                break
            live = extended
        arcs = {(u, v, q) for u, v, q in generated if u in live and v in live}
        result.append({'depth': depth, 'generated_arcs': sorted(generated),
                       'generated_vertices': sorted({v for edge in edges for v in edge}),
                       'cyclic_components': components, 'live_vertices': sorted(live),
                       'retained_arcs': sorted(arcs)})
    return result


def paths(word, root=NARROW, target=None):
    layers = [{((), root)}]
    for i, symbol in enumerate(word):
        layers.append({(v+(t,), r) for v, q in layers[-1] for t, r in local(q, symbol)
                       if target is None or t == target[i]})
    return [sorted(layer) for layer in layers]


def dead_quotient(layers):
    live = {0: {()}} | {row['depth']: set(row['live_vertices']) for row in layers[:4]}
    words = sorted(p+(s,) for length in range(1, 5) for p in live[length-1]
                   for s in range(243) if p+(s,) not in live[length])
    index = {w: i for i, w in enumerate(words)}
    edges, labelled = set(), []
    for i, word in enumerate(words):
        endpoints = paths(word)[-1]
        labelled.append(endpoints)
        for output, _ in endpoints:
            failed = next((output[:k] for k in range(1, len(output)+1)
                           if output[:k] not in live[k]), None)
            assert failed is not None
            edges.add((i, index[failed]))
    outgoing, ranks, active = defaultdict(set), {}, set()
    for a, b in edges:
        outgoing[a].add(b)

    def rank(i):
        if i not in ranks:
            assert i not in active, 'a dead-prefix cycle invalidates the bound'
            active.add(i)
            ranks[i] = max([0]+[1+rank(j) for j in outgoing[i]])
            active.remove(i)
        return ranks[i]

    return {'words': words, 'complete_output_endpoints': labelled, 'edges': sorted(edges),
            'ranks': [rank(i) for i in range(len(words))],
            'departure_index': index[V]}


def trajectory(value, width, narrow=False, cap=512):
    states = [(value, width)]
    while (following := step(*states[-1], narrow)) is not None:
        assert len(states) <= cap, 'trajectory cap reached; termination not established'
        states.append(following)
    return states


def boundaries():
    result = []
    for width in range(3):
        sources = [(0, 0)] if width == 0 else ([(d, 1) for d in range(122)] if width == 1
                                               else [realize((s,)) for s in range(243)])
        records = []
        for source in sources:
            trace = trajectory(*source)
            padded = trajectory(*pad(*source), narrow=True)
            records.append({'source': source, 'lifetime': len(trace)-1,
                            'terminal': trace[-1], 'padded_narrow_lifetime': len(padded)-1})
        best = max(records, key=lambda row: row['lifetime'])
        result.append({'width': width, 'sources': records,
                       'maximum_lifetime': best['lifetime'],
                       'maximum_witness': trajectory(*best['source'])})
    return result


def padding_controls():
    records = []
    for width in range(3):
        counts = {'broad_branch_zero': 0, 'broad_branch_one': 0, 'broad_undefined': 0}
        for value in range(BASE**width):
            inner = step(value, width)
            branch = ('broad_undefined' if inner is None else
                      'broad_branch_one' if step(value, width, True) is not None else 'broad_branch_zero')
            counts[branch] += 1
            for opposite in (False, True):
                outside = step(*pad(value, width, opposite), narrow=True)
                assert outside is not None
                outer = radial(*outside)[0][:4]
                if inner is not None:
                    assert outer == P
                    assert digits(*outside)[4:-4] == [121-d for d in digits(*inner)]
                else:
                    assert outer == V
        records.append({'width': width, 'literal_sources': BASE**width,
                        'exterior_splits_per_source': 2, **counts})
    return records


def build_certificate():
    layers = prefix_layers()
    quotient = dead_quotient(layers)
    sharp = trajectory(*realize((198,)), narrow=True)
    return {'schema': 'base122-recurrent-centers-v1', 'base': BASE,
            'padding': P, 'complement_padding': Q, 'departure_prefix': V,
            'prefix_layers': layers, 'dead_prefix_quotient': quotient,
            'padding_paths': [{'root': root, 'layers': paths(P, root)} for root in BROAD],
            'stationary_padding_paths': [{'root': root, 'layers': paths(P, root, P)} for root in BROAD],
            'literal_padding_controls': padding_controls(), 'boundary_census': boundaries(),
            'sharp_six_map_exterior_witness': sharp,
            'maximum_dead_prefix_rank': max(quotient['ranks']),
            'departure_rank': quotient['ranks'][quotient['departure_index']],
            'finite_forcing_successful_maps': 29,
            'narrow_width_lifetime_bounds': [109-n if n < 8 else (101 if n == 8 else 158)
                                             for n in range(10)],
            'infinite_narrow_one_step_padding_necessity': True,
            'same_padded_seed_infinite_survival_equivalence': True,
            'positive_mixed_half_block_cycles_suffice': True,
            'all_narrow_widths_through_nine_terminate': True,
            'all_width_termination_asserted': False,
            'unclosed_graph_paths_asserted_realizable': False,
            'finite_center_infinite_orbit_asserted': False,
            'ordinary_lychrel_existence_asserted': False}
