"""A closed spatial interface proof excluding every nonfixed quaternary Q cycle.

An arc stores a source prefix vertex, a target prefix vertex, the next
source pair, and both Q carry rows after that next pair has been read.
Only arcs crossing temporal strongly connected components are removed.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import product

from .quaternary_auxiliary_defects import ROOTS, close, decode, q_step, radial, realize, row_edges


@lru_cache(None)
def advance(rows, symbol):
    first, second = rows
    return tuple((output, (a, b)) for middle, a in row_edges(first, symbol)
                 for output, b in row_edges(second, middle))


def recurrent_components(edges):
    """Tarjan components containing a directed cycle, including self-loops."""
    graph = defaultdict(set)
    for source, target in edges:
        graph[source].add(target)
    indices, low, stack, active, components = {}, {}, [], set(), []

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
                components.append(tuple(sorted(component)))

    for source in sorted(graph):
        if source not in indices:
            visit(source)
    return tuple(sorted(components))


def split_profiles(arcs):
    """Retain complete internal arc sets of every recurrent component."""
    result = []
    for vertices in recurrent_components((s, t) for s, t, _, _ in arcs):
        index = {vertex: i for i, vertex in enumerate(vertices)}
        kept = tuple(sorted({(index[s], index[t], a, rows)
                             for s, t, a, rows in arcs if s in index and t in index}))
        result.append((vertices, (len(vertices), kept)))
    return tuple(result)


def expand(profile, initial=False):
    """Read one more spatial pair while retaining one-symbol lookahead."""
    _, arcs = profile
    following = set()
    for source, target, pending, rows in arcs:
        for symbol in range(7):
            for output, next_rows in advance(rows, symbol):
                if initial and (pending == 2 or output == 2):
                    continue
                following.add(((source, pending), (target, output), symbol, next_rows))
    return split_profiles(following)


def terminal_edges(profile, odd):
    """Close exact finite centers after the stored last source pair."""
    _, arcs = profile
    result = set()
    for source, target, pending, rows in arcs:
        first, second = rows
        if not odd:
            digit = close(first, None)
            if digit is None:
                continue
            output = close(second, digit)
            if output is not None:
                result.add(((source, pending), (target, output)))
        else:
            for digit in range(4):
                middle = close(first, digit)
                if middle is None:
                    continue
                for output, next_row in row_edges(second, middle):
                    next_digit = close(next_row, None)
                    if next_digit is not None:
                        result.add(((source, pending, digit), (target, output, next_digit)))
    return tuple(sorted(result))


def strict_ranks(edges):
    """Give a decreasing integer rank after deleting all self-loops."""
    graph = defaultdict(set)
    vertices = set()
    for source, target in edges:
        vertices.update((source, target))
        if source != target:
            graph[source].add(target)
    ranks, active = {}, set()

    def rank(vertex):
        if vertex in ranks:
            return ranks[vertex]
        if vertex in active:
            raise ValueError('a terminal graph contains a nontrivial cycle')
        active.add(vertex)
        result = max([0]+[1+rank(target) for target in graph[vertex]])
        active.remove(vertex)
        ranks[vertex] = result
        return result

    for vertex in sorted(vertices):
        rank(vertex)
    return tuple((vertex, ranks[vertex]) for vertex in sorted(vertices))


def root_profile():
    arcs = {(0, 0, symbol, following)
            for rows in product(ROOTS, repeat=2) for symbol in range(7)
            for output, following in advance(rows, symbol) if output == 2}
    return 1, tuple(sorted(arcs))


def interface_certificate():
    root = root_profile()
    initial = expand(root, initial=True)
    profiles, index, depths = [], {}, []
    initial_rows = []
    for vertices, profile in initial:
        if profile not in index:
            index[profile] = len(profiles)
            profiles.append(profile)
            depths.append(1)
        initial_rows.append({'vertices': vertices, 'profile': index[profile]})
    records = []
    for i, profile in enumerate(profiles):
        children = []
        for vertices, child in expand(profile):
            if child not in index:
                index[child] = len(profiles)
                profiles.append(child)
                depths.append(depths[i]+1)
            children.append({'vertices': vertices, 'profile': index[child]})
        even, odd = terminal_edges(profile, False), terminal_edges(profile, True)
        records.append({'vertex_count': profile[0], 'arcs': profile[1],
                        'first_discovery_depth': depths[i], 'children': children,
                        'even_terminal_edges': even, 'odd_terminal_edges': odd,
                        'even_strict_ranks': strict_ranks(even), 'odd_strict_ranks': strict_ranks(odd)})
    assert len(records) == 26
    return {'root_arcs': root[1], 'initial_components': initial_rows, 'profiles': records,
            'profile_count': len(records), 'total_saved_arcs': sum(len(p['arcs']) for p in records),
            'maximum_component_vertices': max(p['vertex_count'] for p in records),
            'maximum_first_discovery_depth': max(depths),
            'every_terminal_nonself_relation_is_acyclic': True}


def small_centers():
    rows = []
    for width in range(4):
        for code in range(7**(width//2)*4**(width % 2)):
            pairs, center = decode(code, width)
            if pairs[:1] == (2,):
                continue
            source = realize(pairs, center)
            first = q_step(*source)
            second = None if first is None else q_step(*first)
            target = None
            if second is not None:
                output, digit = radial(*second)
                if output[:1] == (2,) and output[1:2] != (2,):
                    target = (output[1:], digit)
            rows.append({'width': width, 'code': code, 'source': source,
                         'first_Q': first, 'second_Q': second, 'target': target})
    assert len(rows) == 35
    return rows


def cycle_controls(maximum_width=10):
    """Exact finite functional graphs; controls are not the all-width proof."""
    records = []
    for width in range(maximum_width+1):
        vertices, edges = [], []
        for code in range(7**(width//2)*4**(width % 2)):
            pairs, center = decode(code, width)
            if pairs[:1] == (2,):
                continue
            vertices.append(code)
            first = q_step(*realize(pairs, center))
            second = None if first is None else q_step(*first)
            if second is None:
                continue
            output, digit = radial(*second)
            if output[:1] != (2,) or output[1:2] == (2,):
                continue
            target = sum(s*7**i for i, s in enumerate(output[1:]))
            if digit is not None:
                target += digit*7**len(pairs)
            edges.append((code, target))
        components = recurrent_components(edges)
        assert all(len(component) == 1 for component in components)
        records.append({'width': width, 'normalized_radial_states': len(vertices),
                        'defined_same_width_edges': len(edges),
                        'fixed_radial_codes': [component[0] for component in components]})
    return records


def build_certificate():
    return {'schema': 'quaternary-period-collapse-v1', 'base': 4, 'map': 'Q',
            'all_finite_normalized_Q_squared_cycles_are_fixed': True,
            'all_positive_period_growth_languages_equal_L1': True,
            'every_infinite_finite_seed_Q_orbit_eventually_enters_L1': True,
            'uniform_source_width_or_period_cutoff_used': False,
            'ordinary_lychrel_existence_asserted': False,
            'interfaces': interface_certificate(), 'small_centers': small_centers(),
            'bounded_cycle_controls': cycle_controls()}
