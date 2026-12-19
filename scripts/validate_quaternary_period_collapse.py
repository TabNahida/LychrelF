"""Independent carry, SCC-refinement, and exact-center proof reconstruction."""
from collections import defaultdict, deque
from functools import lru_cache
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/recurrence_checkpoint_verification.json'
CHECKPOINT_SHA = '03a54a053f2753ef27956b10c388971f9250686c4578aab99c2a013be6db6c36'
CERTIFICATE = 'results/quaternary_period_collapse_certificate.json.gz'
BOUND_FILES = {
    CHECKPOINT, 'docs/quaternary-period-collapse.md',
    'lychrelf/quaternary_recurrent_interfaces.py',
    'scripts/certify_quaternary_period_collapse.py',
    'scripts/validate_quaternary_period_collapse.py',
    'tests/test_quaternary_period_collapse.py',
    'lychrelf/quaternary_auxiliary_defects.py',
    'docs/quaternary-auxiliary-defects.md',
    'docs/quaternary-auxiliary-normalization.md',
    'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py',
}
ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))


def freeze(value):
    return tuple(map(freeze, value)) if isinstance(value, list) else value


@lru_cache(None)
def columns(state, symbol):
    c, d, e, f, pending = state
    result = []
    for cc, dd, ee, ff in product((0, 1), repeat=4):
        first_low = symbol+c-4*cc
        first_high = symbol+dd-4*d
        second_low = first_low+first_high+e-4*ee
        second_high = first_low+first_high+ff-4*f
        if all(0 <= digit < 4 for digit in (first_low, first_high, second_low, second_high)):
            result.append((second_low+pending, (cc, dd, ee, ff, second_high)))
    return tuple(result)


@lru_cache(None)
def two_rows(rows, symbol):
    return tuple((output, (left, right))
                 for middle, left in columns(rows[0], symbol)
                 for output, right in columns(rows[1], middle))


def cyclic_sccs(edges):
    """Kosaraju decomposition; retain singleton components with self-loops."""
    graph, reverse, vertices = defaultdict(set), defaultdict(set), set()
    for source, target in edges:
        graph[source].add(target)
        reverse[target].add(source)
        vertices.update((source, target))
    visited, order = set(), []
    for start in sorted(vertices):
        if start in visited:
            continue
        visited.add(start)
        stack = [(start, iter(sorted(graph[start])))]
        while stack:
            vertex, neighbors = stack[-1]
            following = next(neighbors, None)
            if following is None:
                order.append(vertex)
                stack.pop()
            elif following not in visited:
                visited.add(following)
                stack.append((following, iter(sorted(graph[following]))))
    visited, result = set(), []
    for start in reversed(order):
        if start in visited:
            continue
        visited.add(start)
        todo, component = [start], []
        while todo:
            vertex = todo.pop()
            component.append(vertex)
            for following in reverse[vertex]:
                if following not in visited:
                    visited.add(following)
                    todo.append(following)
        if len(component) > 1 or start in graph[start]:
            result.append(tuple(sorted(component)))
    return tuple(sorted(result))


def successors(profile, initial=False):
    _, arcs = profile
    generated = set()
    for source, target, pending, rows in arcs:
        for symbol in range(7):
            for output, following in two_rows(rows, symbol):
                if initial and (pending == 2 or output == 2):
                    continue
                generated.add(((source, pending), (target, output), symbol, following))
    answer = []
    for component in cyclic_sccs((s, t) for s, t, _, _ in generated):
        labels = {vertex: i for i, vertex in enumerate(component)}
        kept = {(labels[s], labels[t], a, rows) for s, t, a, rows in generated
                if s in labels and t in labels}
        answer.append((component, (len(component), tuple(sorted(kept)))))
    return tuple(answer)


def middle(state, digit):
    c, d, e, f, pending = state
    if digit is None:
        return pending if c == d and e == f else None
    first = 2*digit+c-4*d
    second = 2*first+e-4*f
    return second+pending if 0 <= first < 4 and 0 <= second < 4 else None


def exact_terminal(profile, odd):
    edges = set()
    for source, target, pending, rows in profile[1]:
        left, right = rows
        for digit in (range(4) if odd else (None,)):
            output = middle(left, digit)
            if output is None:
                continue
            if not odd:
                final_pair = middle(right, output)
                if final_pair is not None:
                    edges.add(((source, pending), (target, final_pair)))
            else:
                for final_pair, following in columns(right, output):
                    central_digit = middle(following, None)
                    if central_digit is not None:
                        edges.add(((source, pending, digit), (target, final_pair, central_digit)))
    return tuple(sorted(edges))


def acyclic_ranks(edges):
    """Reverse topological elimination, independently proving no strict cycle."""
    outgoing, incoming, vertices = defaultdict(set), defaultdict(set), set()
    for source, target in edges:
        vertices.update((source, target))
        if source != target:
            outgoing[source].add(target)
            incoming[target].add(source)
    degrees = {v: len(outgoing[v]) for v in vertices}
    queue = deque(v for v in vertices if degrees[v] == 0)
    ranks, processed = {v: 0 for v in vertices}, 0
    while queue:
        target = queue.popleft()
        processed += 1
        for source in incoming[target]:
            ranks[source] = max(ranks[source], ranks[target]+1)
            degrees[source] -= 1
            if degrees[source] == 0:
                queue.append(source)
    assert processed == len(vertices), 'nontrivial terminal cycle'
    return tuple((v, ranks[v]) for v in sorted(vertices))


def verify_interfaces(data):
    root_arcs = tuple(sorted({(0, 0, symbol, following)
                             for rows in product(ROOTS, repeat=2) for symbol in range(7)
                             for output, following in two_rows(rows, symbol) if output == 2}))
    assert freeze(data['root_arcs']) == root_arcs
    root = (1, root_arcs)
    records = data['profiles']
    profiles = []
    for record in records:
        count, arcs = record['vertex_count'], freeze(record['arcs'])
        assert type(count) is int and count > 0 and arcs == tuple(sorted(set(arcs)))
        for source, target, symbol, rows in arcs:
            assert all(type(x) is int for x in (source, target, symbol))
            assert 0 <= source < count and 0 <= target < count and 0 <= symbol <= 6
            assert len(rows) == 2
            for q in rows:
                assert len(q) == 5 and all(type(x) is int for x in q)
                assert all(x in (0, 1) for x in q[:4]) and 0 <= q[4] < 4
        profiles.append((count, arcs))
    assert len(set(profiles)) == len(profiles)
    index = {profile: i for i, profile in enumerate(profiles)}
    initial = [{'vertices': component, 'profile': index[profile]}
               for component, profile in successors(root, initial=True)]
    assert [(freeze(row['vertices']), row['profile']) for row in data['initial_components']] == [
        (row['vertices'], row['profile']) for row in initial]
    following_indices, terminal_total, terminal_loops = [], 0, 0
    for number, (profile, record) in enumerate(zip(profiles, records)):
        children = [(component, index[child]) for component, child in successors(profile)]
        saved = [(freeze(row['vertices']), row['profile']) for row in record['children']]
        assert saved == children, ('incomplete child closure', number)
        following_indices.append([j for _, j in children])
        for odd, label in ((False, 'even'), (True, 'odd')):
            edges = exact_terminal(profile, odd)
            assert freeze(record[label+'_terminal_edges']) == edges, ('terminal relation', number, label)
            ranks = acyclic_ranks(edges)
            assert freeze(record[label+'_strict_ranks']) == ranks, ('terminal rank', number, label)
            terminal_total += len(edges)
            terminal_loops += sum(s == t for s, t in edges)
    distances = {row['profile']: 1 for row in initial}
    queue = deque(distances)
    while queue:
        source = queue.popleft()
        for target in following_indices[source]:
            if target not in distances:
                distances[target] = distances[source]+1
                queue.append(target)
    assert len(distances) == len(profiles), 'unreachable extra profile'
    assert [record['first_discovery_depth'] for record in records] == [distances[i] for i in range(len(profiles))]
    assert data['profile_count'] == len(profiles) == 26
    assert data['total_saved_arcs'] == sum(len(p[1]) for p in profiles) == 2070
    assert data['maximum_component_vertices'] == max(p[0] for p in profiles) == 15
    assert data['maximum_first_discovery_depth'] == max(distances.values()) == 8
    assert data['every_terminal_nonself_relation_is_acyclic'] is True
    return {'profiles': len(profiles), 'complete_saved_arcs': 2070,
            'maximum_prefix_component_vertices': 15, 'maximum_first_discovery_depth': 8,
            'exact_terminal_edges': terminal_total, 'terminal_self_loops': terminal_loops,
            'terminal_graphs_checked': 2*len(profiles)}


def digits_for(code, width):
    pairs, remaining = [], code
    for _ in range(width//2):
        remaining, symbol = divmod(remaining, 7)
        pairs.append(symbol)
    center = remaining if width % 2 else None
    return pairs, center, ([min(s, 3) for s in pairs]
                          + ([] if center is None else [center])
                          + [max(s-3, 0) for s in reversed(pairs)])


def literal_q(word):
    first, carry = [], 0
    for a, b in zip(word, reversed(word)):
        carry, digit = divmod(a+b+carry, 4)
        first.append(digit)
    if carry:
        return None
    result, carry = [], 1
    for a, b in zip(first, reversed(first)):
        carry, digit = divmod(a+b+carry, 4)
        result.append(digit)
    return result+[carry]


def describe(word):
    pairs = tuple(word[i]+word[-i-1] for i in range(len(word)//2))
    return pairs, word[len(word)//2] if len(word) % 2 else None


def value(word):
    return sum(digit*4**i for i, digit in enumerate(word))


def verify_small(rows):
    index, edges = 0, defaultdict(list)
    for width in range(4):
        for code in range(7**(width//2)*4**(width % 2)):
            pairs, center, word = digits_for(code, width)
            if pairs[:1] == [2]:
                continue
            first = literal_q(word)
            second = None if first is None else literal_q(first)
            target = None
            if second is not None:
                output, digit = describe(second)
                if output[:1] == (2,) and output[1:2] != (2,):
                    target = (output[1:], digit)
                    edges[width].append(((tuple(pairs), center), target))
            expected = {'width': width, 'code': code, 'source': [value(word), width],
                        'first_Q': None if first is None else [value(first), len(first)],
                        'second_Q': None if second is None else [value(second), len(second)],
                        'target': None if target is None else [list(target[0]), target[1]]}
            assert rows[index] == expected, ('small source', width, code)
            index += 1
    assert index == len(rows) == 35
    cycles = []
    for width, graph in edges.items():
        acyclic_ranks(graph)
        cycles.extend((width, source) for source, target in graph if source == target)
    assert cycles == [(0, ((), None)), (1, ((), 1))]
    return {'normalized_radial_sources': index, 'cyclic_sources': cycles}


def verify_controls(records):
    assert [row['width'] for row in records] == list(range(11))
    checked = 0
    for record in records:
        width, population, edges = record['width'], 0, []
        for code in range(7**(width//2)*4**(width % 2)):
            pairs, center, word = digits_for(code, width)
            if pairs[:1] == [2]:
                continue
            population += 1
            first = literal_q(word)
            second = None if first is None else literal_q(first)
            if second is None:
                continue
            output, digit = describe(second)
            if output[:1] != (2,) or output[1:2] == (2,):
                continue
            target = sum(s*7**i for i, s in enumerate(output[1:]))
            if digit is not None:
                target += digit*7**len(pairs)
            edges.append((code, target))
        acyclic_ranks(edges)
        fixed = sorted(source for source, target in edges if source == target)
        assert record == {'width': width, 'normalized_radial_states': population,
                          'defined_same_width_edges': len(edges), 'fixed_radial_codes': fixed}
        checked += population
    return checked


def check_scope(data):
    assert data['schema'] == 'quaternary-period-collapse-v1'
    assert data['base'] == 4 and data['map'] == 'Q'
    for flag in ('all_finite_normalized_Q_squared_cycles_are_fixed',
                 'all_positive_period_growth_languages_equal_L1',
                 'every_infinite_finite_seed_Q_orbit_eventually_enters_L1'):
        assert data[flag] is True
    assert data['uniform_source_width_or_period_cutoff_used'] is False
    assert data['ordinary_lychrel_existence_asserted'] is False


def validate(data, hashes=True):
    check_scope(data)
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1351
    assert set(data['source_hashes']) == BOUND_FILES
    if hashes:
        for name, digest in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    interfaces = verify_interfaces(data['interfaces'])
    boundary = verify_small(data['small_centers'])
    controls = verify_controls(data['bounded_cycle_controls'])
    return {'status': 'quaternary_period_collapse_independently_verified',
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 1351, 'interfaces': interfaces,
            'small_boundary': boundary, 'bounded_normalized_states_checked': controls,
            'imports_producer_arithmetic': False,
            'all_finite_normalized_Q_squared_cycles_are_fixed': True,
            'all_positive_period_growth_languages_equal_L1': True,
            'every_infinite_finite_seed_Q_orbit_eventually_enters_L1': True,
            'ordinary_lychrel_existence_asserted': False}


if __name__ == '__main__':
    path = ROOT/CERTIFICATE
    data = json.loads(gzip.decompress(path.read_bytes()))
    report = validate(data)
    report.update(certificate=CERTIFICATE, certificate_sha256=sha256(path.read_bytes()).hexdigest())
    (ROOT/'results/quaternary_period_collapse_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))
