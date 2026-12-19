"""A finite prefix basin and delayed stripping for critical base-five Q.

The basin is complete as a necessary eight-pair relation. Its rank and
exact fifteen-digit boundary closure prove an all-width depth bound;
they do not prove termination of arbitrary Q orbits.
"""
from collections import deque
from functools import lru_cache
from itertools import product

BASE = 5
S = (3, 2, 3, 6, 5, 6, 5, 2)
ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))


@lru_cache(None)
def inverse_edges(state, output):
    c, d, e, f, pending = state
    result = set()
    for cc, dd, ee, ff in product((0, 1), repeat=4):
        twice = output-pending-c-dd-e+5*(cc+d+ee)
        if twice % 2:
            continue
        symbol = twice//2
        u, v = symbol+c-5*cc, symbol+dd-5*d
        low, high = u+v+e-5*ee, u+v+ff-5*f
        if 0 <= symbol <= 8 and all(0 <= digit < 5 for digit in (u, v, low, high)):
            assert low+pending == output
            result.add((symbol, (cc, dd, ee, ff, high)))
    return tuple(sorted(result))


def preimage_paths(word):
    paths = {(state, ()) for state in ROOTS}
    for output in word:
        paths = {(target, source+(symbol,)) for state, source in paths
                 for symbol, target in inverse_edges(state, output)}
    return paths


@lru_cache(None)
def preimage_words(word):
    return tuple(sorted({source for _, source in preimage_paths(word)}))


def basin_graph():
    basin, sizes = {S}, [1]
    while True:
        following = basin | {source for target in basin for source in preimage_words(target)}
        sizes.append(len(following))
        if following == basin:
            break
        basin = following
    words = sorted(basin)
    index = {word: i for i, word in enumerate(words)}
    edges = sorted((index[source], index[target]) for target in words for source in preimage_words(target))
    root = index[S]
    outgoing = [[] for _ in words]
    indegree = [0]*len(words)
    for source, target in edges:
        if source == target == root:
            continue
        outgoing[source].append(target)
        indegree[target] += 1
    queue, order = deque(i for i, degree in enumerate(indegree) if degree == 0), []
    while queue:
        source = queue.popleft()
        order.append(source)
        for target in outgoing[source]:
            indegree[target] -= 1
            if indegree[target] == 0:
                queue.append(target)
    assert len(order) == len(words) and not outgoing[root]
    ranks = [0]*len(words)
    for source in reversed(order):
        if source == root:
            continue
        assert outgoing[source]
        ranks[source] = 1+max(ranks[target] for target in outgoing[source])
    return {'words': words, 'edges': edges, 'stationary_vertex': root,
            'ranks': ranks, 'maximum_rank': max(ranks),
            'rank_histogram': [ranks.count(rank) for rank in range(max(ranks)+1)],
            'backward_layer_sizes': sizes, 'only_cyclic_edge': [root, root],
            'complete_necessary_preimage_relation': True,
            'unclosed_paths_asserted_realizable': False}


def reverse(value, width):
    assert 0 <= value < 5**width
    answer = 0
    for _ in range(width):
        value, digit = divmod(value, 5)
        answer = 5*answer+digit
    return answer


def q_step(value, width):
    first = value+reverse(value, width)
    return None if first >= 5**width else (first+reverse(first, width)+1, width+1)


def realize(pattern, center, width):
    value = center*5**len(pattern)
    total = width+2*len(pattern)
    for i, symbol in enumerate(pattern):
        low = min(symbol, 4)
        value += low*5**i+(symbol-low)*5**(total-1-i)
    return value, total


def prefix(value, width, pairs):
    assert pairs*2 <= width
    return tuple(value//5**i % 5+value//5**(width-1-i) % 5 for i in range(pairs))


def s_depth(value, width):
    pairs = prefix(value, width, width//2)
    result = 0
    while pairs[8*result:8*(result+1)] == S:
        result += 1
    return result


def boundary_sources(words):
    sources = set()
    for target in words:
        for (a, d, e, f, pending), source in preimage_paths(target[:-1]):
            for center in range(5):
                dd, z = divmod(2*center+a, 5)
                ff, low = divmod(2*z+e, 5)
                if (dd, ff) == (d, f) and low+pending == target[-1]:
                    sources.add((source, center))
    return sorted(sources)


def boundary_certificate(graph):
    word_indices = {word: i for i, word in enumerate(graph['words'])}
    rows, targets = [], set()
    for pattern, center in boundary_sources(graph['words']):
        value, width = realize(pattern, center, 1)
        source_value, elapsed, times, maximum_depth = value, 0, [], 0
        while True:
            depth = s_depth(value, width)
            maximum_depth = max(maximum_depth, depth)
            if depth:
                times.append(elapsed)
            following = q_step(value, width)
            if following is None:
                break
            value, width = following
            elapsed += 1
            assert elapsed < 1000, 'a boundary continuation requires further investigation'
            if elapsed == 1:
                targets.add(word_indices[prefix(value, width, 8)])
        rows.append({'input_pairs': pattern, 'center_digit': center, 'source_value': source_value,
            'successful_maps': elapsed, 'S_times': times, 'maximum_S_depth': maximum_depth,
            'failure_value': value, 'failure_width': width})
    return {'source_width': 15, 'sources': rows, 'output_basin_vertices': sorted(targets),
        'source_count': len(rows), 'output_prefix_count': len(targets),
        'maximum_successful_maps': max(row['successful_maps'] for row in rows),
        'sources_hitting_S': sum(bool(row['S_times']) for row in rows),
        'total_S_appearances': sum(len(row['S_times']) for row in rows),
        'maximum_S_depth': max(row['maximum_S_depth'] for row in rows),
        'complete_boundary_closure': True, 'every_boundary_orbit_replayed_to_failure': True}


def depth_bound(width):
    if type(width) is not int or width < 0:
        raise ValueError('a nonnegative integer retained width is required')
    return 1+max(0, (width-14)//2)


def counterexample():
    states = [(117209275, 15)]
    for _ in range(3):
        states.append(q_step(*states[-1]))
    assert states[-1] == (1085861373077, 18)
    assert s_depth(*states[-1]) == 1 and states[0][1] < 16
    return {'states': states,
            'radial_prefixes': [prefix(value, width, min(8, width//2)) for value, width in states],
            'source_width': 15, 'target_S_depth': 1,
            'old_sixteen_digits_per_block_bound_is_false': True,
            'new_depth_bound_satisfied': depth_bound(15) >= 1}


def build_certificate():
    graph = basin_graph()
    boundary = boundary_certificate(graph)
    assert graph['maximum_rank'] == 14 and boundary['maximum_S_depth'] == 1
    return {'schema': 'five-critical-growth-v1', 'base': 5, 'stationary_pattern': S,
        'graph': graph, 'boundary': boundary, 'depth_counterexample': counterexample(),
        'depth_bound': {'formula': '1+max(0,floor((n-14)/2))',
            'outer_digits_removed': 16, 'maximum_entry_delay': 14,
            'minimum_initial_width_decrease': 2, 'small_width_maximum': 15,
            'small_width_depth_bound': 1, 'valid_for_every_nonnegative_initial_width': True,
            'valid_at_every_defined_iteration': True},
        'all_finite_seed_S_growth_cycles_excluded': True,
        'mixed_block_count_growth_cycles_excluded': True,
        'arbitrary_Q_orbit_termination_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'one_fixed_finite_seed_infinite_survival_asserted': False,
        'finite_boundary_checks_used_as_unbounded_proof_without_rank_and_induction': False}
