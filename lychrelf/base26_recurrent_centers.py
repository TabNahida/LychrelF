"""Exact exterior recurrence and a conditional center reduction in base 26.

The narrow maps fix the second terminal carry to one.  The broad maps
retain both terminal carries.  Projected symbol cycles do not assert a
finite realization or an infinite orbit.
"""
from collections import defaultdict

from .stationary_plateau_buffers import transitions

BASE = 26
NARROW = (((0, 0, 0, 1, 13),), ((1, 0, 0, 1, 1),))
BROAD = (tuple((0, 0, 0, f, 12+f) for f in (0, 1)),
         tuple((1, 0, 0, f, f) for f in (0, 1)))
STRIPPED = (((0, 1, 1, 0, 7), (0, 1, 1, 1, 8)),
            ((0, 0, 1, 0, 15), (0, 0, 1, 1, 16)))
PADDING = ((16, 40, 31, 31, 35, 16, 26, 34, 26, 19, 6),
           (20, 12, 16, 24, 31, 28, 10, 19, 19, 15, 26))
STABLE = (16, 20)


def reverse(value, width):
    answer = 0
    for _ in range(width):
        value, digit = divmod(value, BASE)
        answer = BASE*answer+digit
    assert value == 0
    return answer


def branch_step(value, width, state):
    a, d, e, f, k = state
    power = BASE**width
    first = value+reverse(value, width)+a-d*power
    if not 0 <= first < power:
        return None
    second = first+reverse(first, width)+e
    if not f*power <= second < (f+1)*power:
        return None
    return (k-f)*power+second, width+1


def step(value, width, phase, roots=NARROW):
    if type(width) is not int or width < 0 or not 0 <= value < BASE**width or phase not in (0, 1):
        raise ValueError('invalid retained center or phase')
    outputs = {out for state in roots[phase]
               if (out := branch_step(value, width, state)) is not None}
    assert len(outputs) <= 1
    return next(iter(outputs), None)


def radial(value, width):
    digits = []
    for _ in range(width):
        value, digit = divmod(value, BASE)
        digits.append(digit)
    assert value == 0
    return tuple(digits[i]+digits[-1-i] for i in range(width//2)), \
        digits[width//2] if width % 2 else None


def realize(pairs, middle=None):
    digits = [min(s, 25) for s in pairs]+([] if middle is None else [middle])+[
        max(s-25, 0) for s in reversed(pairs)]
    return sum(d*BASE**i for i, d in enumerate(digits)), len(digits)


def recurrent_components(edges):
    """Tarjan SCCs that contain a directed cycle, including singleton loops."""
    graph = defaultdict(set)
    for source, target in edges:
        graph[source].add(target)
    indices, low, stack, active, result = {}, {}, [], set(), []

    def visit(source):
        indices[source] = low[source] = len(indices)
        stack.append(source)
        active.add(source)
        for target in sorted(graph.get(source, ())):
            if target not in indices:
                visit(target)
                low[source] = min(low[source], low[target])
            elif target in active:
                low[source] = min(low[source], indices[target])
        if low[source] == indices[source]:
            component = []
            while True:
                target = stack.pop()
                active.remove(target)
                component.append(target)
                if target == source:
                    break
            if len(component) > 1 or source in graph.get(source, ()):
                result.append(tuple(sorted(component)))

    for vertex in sorted(graph):
        if vertex not in indices:
            visit(vertex)
    return tuple(sorted(result))


def symbol_graph(roots):
    labelled = tuple(sorted((phase, source, target, state, following)
                           for phase in (0, 1) for state in roots[phase]
                           for source in range(51)
                           for target, following in transitions(BASE, state, source)))
    edges = tuple(sorted({((p, s), (1-p, t)) for p, s, t, _, _ in labelled}))
    components = recurrent_components(edges)
    cyclic = {v for component in components for v in component}
    # Backward reachability retains every vertex with any infinite path.
    live = set(cyclic)
    while True:
        following = live | {s for s, t in edges if t in live}
        if following == live:
            break
        live = following
    outgoing = defaultdict(set)
    for s, t in edges:
        outgoing[s].add(t)
    ranks = {}

    def rank(vertex):
        if vertex not in ranks:
            ranks[vertex] = max([0]+[1+rank(t) for t in outgoing[vertex]])
        return ranks[vertex]

    for p in (0, 1):
        for s in range(51):
            if (p, s) not in live:
                rank((p, s))
    precycle = {vertex: 0 for vertex in cyclic}

    def precycle_rank(vertex):
        if vertex not in precycle:
            precycle[vertex] = 1+max(precycle_rank(t) for t in outgoing[vertex] if t in live)
        return precycle[vertex]

    for vertex in live:
        precycle_rank(vertex)
    return {'roots': roots, 'labelled_edges': labelled, 'edges': edges,
            'cyclic_components': components, 'infinite_path_vertices': tuple(sorted(live)),
            'finite_ranks': tuple(sorted(ranks.items())),
            'precycle_ranks': tuple(sorted(precycle.items()))}


def trajectory(value, width, phase, count, roots=NARROW):
    states = [(value, width)]
    for elapsed in range(count):
        following = step(*states[-1], (phase+elapsed) % 2, roots)
        if following is None:
            break
        states.append(following)
    return {'phase': phase, 'requested_maps': count, 'states': states,
            'radial_states': [radial(*state) for state in states],
            'next_map_defined': step(*states[-1], (phase+len(states)-1) % 2, roots) is not None}


def boundary_controls():
    records = []
    for phase in (0, 1):
        for width in (0, 1):
            lifetimes = [len(trajectory(c, width, phase, 8)['states'])-1
                         for c in range(BASE**width)]
            records.append({'phase': phase, 'width': width, 'lifetimes': lifetimes})
    return records


def stripping_controls():
    """Check both directions of the stable-edge law on every radial width <= 3."""
    records = []
    for phase in (0, 1):
        for width in range(4):
            total, stable, other, failed = 0, 0, 0, 0
            for code in range(51**(width//2)*26**(width % 2)):
                pairs, remaining = [], code
                for _ in range(width//2):
                    remaining, symbol = divmod(remaining, 51)
                    pairs.append(symbol)
                middle = remaining if width % 2 else None
                center = realize(pairs, middle)
                inside = step(*center, phase, STRIPPED)
                outside = step(*realize((STABLE[phase],)+tuple(pairs), middle), phase)
                total += 1
                if outside is None:
                    assert inside is None
                    failed += 1
                else:
                    word, digit = radial(*outside)
                    if word[0] == STABLE[1-phase]:
                        assert inside is not None and radial(*inside) == (word[1:], digit)
                        stable += 1
                    else:
                        assert inside is None
                        other += 1
            records.append({'phase': phase, 'center_width': width, 'sources': total,
                            'stable_edges': stable, 'other_edges': other, 'undefined': failed})
    return records


def build_certificate():
    narrow, broad, stripped = map(symbol_graph, (NARROW, BROAD, STRIPPED))
    selected = [(p, s, t, q, r) for p, s, t, q, r in narrow['labelled_edges']
                if (s, t) == (STABLE[p], STABLE[1-p])]
    assert {row[4] for row in selected if row[0] == 0} == set(STRIPPED[0])
    assert {row[4] for row in selected if row[0] == 1} == set(STRIPPED[1])
    return {'schema': 'base26-recurrent-centers-v1', 'base': BASE,
            'narrow': narrow, 'broad': broad, 'stripped': stripped,
            'stable_symbols': STABLE, 'stable_edge_labels': selected,
            'padding': PADDING, 'rotated_padding': tuple(s[1:]+s[:1] for s in PADDING),
            'narrow_finite_rank_maximum': max(rank for _, rank in narrow['finite_ranks']),
            'small_boundary_controls': boundary_controls(),
            'stripping_controls': stripping_controls(),
            'sharp_five_map_witness': trajectory(17, 2, 0, 6),
            'nonstationary_second_pair_witness': trajectory(*realize((16, 40), 4), 0, 22),
            'broad_seven_map_witness': trajectory(4, 2, 0, 8, BROAD),
            'narrow_all_width_stable_exterior_necessity': True,
            'narrow_all_positive_block_return_stripping_equivalence': True,
            'broad_infinite_exterior_enters_ten_vertex_scc_within_three_maps': True,
            'stripping_global_domain_equality_asserted': False,
            'broad_exterior_rigidity_asserted': False,
            'finite_center_infinite_orbit_asserted': False,
            'ordinary_lychrel_existence_asserted': False}
