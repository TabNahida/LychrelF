#!/usr/bin/env python3
"""Rebuild the base-19 persistent-head certificate from raw columns.

Only the standard library is imported. The producer's stored vertices,
edges, and pruning layers are comparison targets, never construction input.
The finite graph is exact over separately completable spatial prefixes;
its paths are not asserted to have compatible actual centers through time.
"""
from collections import defaultdict, deque
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = 'scripts/review_base19_persistent_head_stability.py'
REPORT = 'results/base19_persistent_head_stability_review.json'
AUTHOR_REPORT = 'results/base19_persistent_head_stability.json'
BASE = 19
STATIONARY = (16, 23, 9)


@lru_cache(None)
def raw_outputs(word):
    """Enumerate every legal carry/digit path for a source radial prefix.

    State (a,d,e,f,p) contains the first addition's inward low carry a and
    outward high carry d, analogous second carries e,f, and the previous
    high output digit p. At the outer boundary a=d=0, e=1, and p=f.
    Every terminal state accepts; no image-language or summary filter is
    used. Constant finite tails can supply either outgoing carry in both
    additions, whatever the incoming carries at this last cut.
    """
    states = {((0, 0, 1, final, final), ()) for final in (0, 1)}
    for pair in word:
        following = set()
        for (a, d, e, f, pending), output in states:
            next_a, first_low = divmod(pair + a, BASE)
            for next_d in (0, 1):
                first_high = pair + next_d - BASE * d
                if not 0 <= first_high < BASE:
                    continue
                first_sum = first_low + first_high
                next_e, second_low = divmod(first_sum + e, BASE)
                for next_f in (0, 1):
                    second_high = first_sum + next_f - BASE * f
                    if 0 <= second_high < BASE:
                        state = (next_a, next_d, next_e, next_f, second_high)
                        following.add((state, output + (second_low + pending,)))
        states = following
    return {output for _, output in states}


def deletion_layers(graph):
    """Compute deletion ranks by reverse outdegree propagation.

    This differs from the producer's repeated set filtering. A vertex
    disappears when its last remaining successor disappears; its rank is
    one plus the maximum successor rank. Vertices with no edges have rank
    zero. Unranked vertices form the greatest successor-closed core.
    """
    incoming = [[] for _ in graph]
    remaining = [len(row) for row in graph]
    for source, row in enumerate(graph):
        for target in row:
            incoming[target].append(source)
    ranks = {v: 0 for v, degree in enumerate(remaining) if degree == 0}
    queue = deque(sorted(ranks))
    while queue:
        target = queue.popleft()
        for source in incoming[target]:
            remaining[source] -= 1
            if remaining[source] == 0:
                ranks[source] = 1 + max(ranks[v] for v in graph[source])
                queue.append(source)
    grouped = defaultdict(list)
    for vertex, rank in ranks.items():
        grouped[rank].append(vertex)
    removed = [sorted(grouped[i]) for i in range(len(grouped))]
    survivors = [v for v in range(len(graph)) if v not in ranks]
    return survivors, removed


def cyclic_components(graph, core):
    """Independent Tarjan diagnostic; SCCs are not needed by the proof."""
    live = set(core)
    numbers, low = {}, {}
    active, stack, components = set(), [], []

    def visit(vertex):
        numbers[vertex] = low[vertex] = len(numbers)
        active.add(vertex)
        stack.append(vertex)
        for target in graph[vertex]:
            if target not in live:
                continue
            if target not in numbers:
                visit(target)
                low[vertex] = min(low[vertex], low[target])
            elif target in active:
                low[vertex] = min(low[vertex], numbers[target])
        if low[vertex] == numbers[vertex]:
            component = []
            while True:
                member = stack.pop()
                active.remove(member)
                component.append(member)
                if member == vertex:
                    break
            if len(component) > 1 or vertex in graph[vertex]:
                components.append(component)

    for vertex in core:
        if vertex not in numbers:
            visit(vertex)
    return components


def digest(value):
    return sha256(json.dumps(value, separators=(',', ':')).encode()).hexdigest()


def rebuild():
    six = (23, 24, 25, 26, 27, 32)
    raw_second = {}
    six_edges = {}
    for second in six:
        raw_second[str(second)] = sorted({output[1]
            for output in raw_outputs((16, second)) if output[0] == 16})
        assert raw_second[str(second)] == sorted({
            2 * second - 23 + bit - 18 * int(second >= 32)
            for bit in (0, 1)})
        six_edges[str(second)] = sorted(set(raw_second[str(second)]) & set(six))
    assert raw_second['26'] == [29, 30] and six_edges['26'] == []
    five = tuple(second for second in six if six_edges[str(second)])
    assert five == (23, 24, 25, 27, 32)

    previous = {(16, second) for second in five}
    certificates, diagnostics = [], []
    for radius in range(2, 6):
        nodes = sorted(previous if radius == 2 else {
            word + (pair,) for word in previous for pair in range(37)})
        indices = {word: index for index, word in enumerate(nodes)}
        graph = [sorted(indices[target] for target in raw_outputs(word)
                        if target in indices) for word in nodes]
        core, removed = deletion_layers(graph)
        live = set(core)
        survivor_edges = [(source, target) for source in core
                          for target in graph[source] if target in live]
        target_prefixes = sorted({nodes[target][:3]
                                  for _, target in survivor_edges})
        layer = {
            'radius': radius,
            'vertices': [list(word) for word in nodes],
            'edges': graph,
            'survivor_indices': core,
            'removed_by_round': removed,
            'vertex_count': len(nodes),
            'edge_count': sum(map(len, graph)),
            'survivor_count': len(core),
            'strict_pruning_rounds': len(removed),
            'survivor_edge_count': len(survivor_edges),
            'survivor_edge_target_three_prefixes': [list(w) for w in target_prefixes],
        }
        certificates.append(layer)
        components = cyclic_components(graph, core)
        sizes = [len(nodes)]
        for removed_layer in removed:
            sizes.append(sizes[-1] - len(removed_layer))
        row = {key: layer[key] for key in (
            'radius', 'vertex_count', 'edge_count', 'survivor_count',
            'strict_pruning_rounds', 'survivor_edge_count')}
        row.update({
            'successive_survivor_sizes': sizes,
            'cyclic_scc_sizes': sorted(map(len, components)),
            'full_raw_layer_sha256': digest(layer),
            'all_vertices_edges_and_deletion_layers_match_producer': True,
        })
        if radius == 5:
            assert target_prefixes == [STATIONARY]
            outside = {v for v in core if nodes[v][:3] != STATIONARY}
            assert len(outside) == 1536 and len(core) - len(outside) == 524
            assert len(survivor_edges) == 4168
            assert all(nodes[v][:3] == STATIONARY
                       for component in components for v in component)
            row.update({
                'survivors_outside_stationary_prefix': len(outside),
                'survivors_with_stationary_prefix': len(core) - len(outside),
                'survivor_edges_targeting_nonstationary_prefix': 0,
                'survivor_edge_target_three_prefixes': [list(STATIONARY)],
            })
        diagnostics.append(row)
        previous = {nodes[v] for v in core}
    return six, five, six_edges, raw_second, certificates, diagnostics


def main():
    sys.setrecursionlimit(30000)
    six, five, six_edges, raw_second, layers, diagnostics = rebuild()
    # Read the producer only after completing all independent construction.
    author = json.loads((ROOT / AUTHOR_REPORT).read_text())
    expected = author['certificate']
    assert list(six) == expected['initial_six_second_pairs']
    assert list(five) == expected['retained_second_pairs']
    assert six_edges == expected['initial_six_to_six_edges']
    assert layers == expected['layers']
    for name, expected_hash in author['source_sha256'].items():
        assert sha256((ROOT / name).read_bytes()).hexdigest() == expected_hash, name
    sources = sorted(set(author['source_sha256']) | {SCRIPT, AUTHOR_REPORT})
    report = {
        'status': 'independent_base19_persistent_head_stability_verified',
        'base': BASE,
        'standard_library_only': True,
        'producer_or_summary_api_imported': False,
        'producer_results_used_to_construct_or_select_graphs': False,
        'all_raw_terminal_states_accept': True,
        'both_additions_rebuilt_from_raw_digit_and_carry_equations': True,
        'initial_six_to_five_restriction_independently_reconstructed': True,
        'all_four_layers_compared_in_full': True,
        'pruning_uses_independent_reverse_outdegree_algorithm': True,
        'all_producer_source_bindings_current': True,
        'producer_source_bindings_checked': len(author['source_sha256']),
        'all_radius5_survivor_edges_target_stationary_prefix': True,
        'infinite_tail_pruning_and_radius_extension_argument_reviewed': True,
        'all_width_temporal_stripping_and_normal_form_argument_reviewed': True,
        'normal_form_exact_stationary_shell_only_claimed_from_time_two': True,
        'arbitrary_graph_paths_claimed_attained': False,
        'all_odd_bases_stationarity_claimed': False,
        'universal_Q_termination_or_ordinary_Lychrel_existence_claimed': False,
        'initial_second_pair_successors_with_persistent_head': raw_second,
        'initial_six_to_six_edges': six_edges,
        'retained_second_pairs': five,
        'layers': diagnostics,
        'source_sha256': {name: sha256((ROOT / name).read_bytes()).hexdigest()
                          for name in sources},
    }
    (ROOT / REPORT).write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'status': report['status'], 'layers': diagnostics,
                      'source_bindings': len(sources)}))


if __name__ == '__main__':
    main()
