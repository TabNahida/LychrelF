#!/usr/bin/env python3
"""Finite head-16 exit certificates, using unrestricted raw carry columns.

The graph is constructed without importing any repository dynamics code.
All final carry states accept. The four nested prefix graphs are stored in
full, with deletion layers computed by reverse outdegree propagation.
"""
from collections import defaultdict, deque
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = 'scripts/verify_base19_finite_head_exit.py'
PAPER = 'docs/base19-finite-head-exit.md'
REPORT = 'results/base19_finite_head_exit.json'
WITNESSES = 'results/base19_nonstationary_cycle_bound.json'
BASE = 19
STATIONARY = (16, 23, 9)


@lru_cache(None)
def raw_outputs(word):
    """Emit every prefix permitted by the two additions' raw columns.

    State (a,d,e,f,p) holds low/high first carries, low/high second
    carries, and the pending high output digit. The pending digit accounts
    for Q increasing retained width by one. Every terminal state accepts.
    """
    states = {((0, 0, 1, final, final), ()) for final in (0, 1)}
    for pair in word:
        following = set()
        for (a, d, e, f, pending), output in states:
            A, low = divmod(pair + a, BASE)
            for D in (0, 1):
                high = pair + D - BASE * d
                if not 0 <= high < BASE:
                    continue
                E, low_output = divmod(low + high + e, BASE)
                for F in (0, 1):
                    high_output = low + high + F - BASE * f
                    if 0 <= high_output < BASE:
                        state = (A, D, E, F, high_output)
                        following.add((state, output + (low_output + pending,)))
        states = following
    return {output for _, output in states}


def prune(graph):
    reverse = [[] for _ in graph]
    degrees = list(map(len, graph))
    for source, targets in enumerate(graph):
        for target in targets:
            reverse[target].append(source)
    rank = {i: 0 for i, degree in enumerate(degrees) if degree == 0}
    queue = deque(sorted(rank))
    while queue:
        target = queue.popleft()
        for source in reverse[target]:
            degrees[source] -= 1
            if degrees[source] == 0:
                rank[source] = 1 + max(rank[v] for v in graph[source])
                queue.append(source)
    grouped = defaultdict(list)
    for source, depth in rank.items():
        grouped[depth].append(source)
    removed = [sorted(grouped[i]) for i in range(len(grouped))]
    core = [i for i in range(len(graph)) if i not in rank]
    live = set(core)
    assert all(set(graph[i]) & live for i in core)
    for source, depth in rank.items():
        assert not (set(graph[source]) & live)
        assert depth == (1 + max(rank[v] for v in graph[source])
                         if graph[source] else 0)
    return core, removed


def graph_certificate():
    previous = {(16, pair) for pair in range(37)}
    layers = []
    for radius in range(2, 6):
        nodes = sorted(previous if radius == 2 else {
            word + (pair,) for word in previous for pair in range(37)
            if (word + (pair,))[:3] != STATIONARY})
        index = {word: i for i, word in enumerate(nodes)}
        graph = [sorted(index[target] for target in raw_outputs(word)
                        if target in index) for word in nodes]
        core, removed = prune(graph)
        layers.append({
            'radius': radius,
            'vertices': [list(word) for word in nodes],
            'edges': graph,
            'survivor_indices': core,
            'removed_by_round': removed,
            'vertex_count': len(nodes),
            'edge_count': sum(map(len, graph)),
            'survivor_count': len(core),
            'strict_pruning_rounds': len(removed),
            'removal_layer_sizes': list(map(len, removed)),
        })
        previous = {nodes[i] for i in core}
    counts = [(row['vertex_count'], row['edge_count'], row['survivor_count'],
               row['strict_pruning_rounds']) for row in layers]
    assert counts == [(37, 39, 10, 5), (369, 535, 78, 7),
                      (2886, 4068, 82, 8), (3034, 3114, 0, 7)]
    rounds = [row['strict_pruning_rounds'] for row in layers]
    assert sum(rounds) == 27 and not layers[-1]['survivor_indices']
    return {
        'source_width_threshold_for_all_five_genuine_pairs': 10,
        'initial_second_pairs': list(range(37)),
        'stationary_prefix_excluded_from_radius_three': list(STATIONARY),
        'layers': layers,
        'lookahead_rounds': rounds,
        'total_lookahead_maps': sum(rounds),
        'maximum_head16_no_stationary_segment_edges': sum(rounds) - 1,
    }


def reverse(value, width):
    answer = 0
    for _ in range(width):
        value, digit = divmod(value, BASE)
        answer = BASE * answer + digit
    assert value == 0
    return answer


def q(value, width):
    first = value + reverse(value, width)
    if first >= BASE**width:
        return None
    return first + reverse(first, width) + 1, width + 1


def digits(value, width):
    answer = []
    for _ in range(width):
        value, digit = divmod(value, BASE)
        answer.append(digit)
    assert value == 0
    return answer


def pairs(value, width):
    word = digits(value, width)
    return tuple(word[j] + word[-j - 1] for j in range(width // 2))


def head_exit(value, width):
    assert width >= 4 and pairs(value, width)[0] == 16
    assert pairs(value, width)[:3] != STATIONARY
    limit = 27 + max(0, 10 - width)
    states = []
    for time in range(limit + 1):
        profile = pairs(value, width)
        assert profile[:3] != STATIONARY
        states.append({'time': time, 'width': width, 'value': value,
                       'radial_profile': profile})
        if profile[0] != 16:
            assert profile[0] == 15
            return {'exit_map': time, 'proved_bound_for_initial_width': limit,
                    'states': states}
        following = q(value, width)
        assert following is not None
        value, width = following
    raise AssertionError('The certified finite head bound was exceeded')


def small_width_controls():
    # Every defined width-one source has c<=9. Every defined width-two
    # source has pair sum A<=18, and its next word depends only on A.
    width_two_heads, width_three_heads = [], []
    for center in range(10):
        value, width = q(center, 1)
        assert value == 4 * center + 1 and width == 2
        head = pairs(value, width)[0]
        assert head % 2 == 1
        width_two_heads.append(head)
    for pair in range(19):
        value, width = q(pair, 2)
        assert value == 40 * pair + 1 and width == 3
        head = pairs(value, width)[0]
        assert head == (2 * pair + 1 if pair <= 8 else 2 * pair - 17)
        assert head % 2 == 1
        width_three_heads.append(head)

    # New bounded controls at the smallest possible actual-image width.
    # All 19*19 radial source profiles of width three with head<=18
    # are checked; sources with larger heads cannot have a defined Q.
    actual_images = []
    for outer in range(19):
        for middle in range(19):
            source = outer + BASE * middle
            image = q(source, 3)
            if image is None or pairs(*image)[0] != 16:
                continue
            record = head_exit(*image)
            record.update({'source_width': 3, 'source_value': source,
                           'source_radial_pair': outer, 'source_middle': middle})
            actual_images.append(record)
    assert len(actual_images) == 18
    assert max(row['exit_map'] for row in actual_images) == 7
    return {'complete_width_one_source_profiles': 10,
            'complete_defined_width_two_source_profiles': 19,
            'width_two_image_heads': width_two_heads,
            'width_three_image_heads': width_three_heads,
            'width_three_source_profiles_checked': 361,
            'actual_width_four_head16_images': actual_images,
            'maximum_observed_width_four_exit_map': 7}


def saved_actual_image_controls():
    saved = json.loads((ROOT / WITNESSES).read_text())
    for name, expected in saved['source_sha256'].items():
        assert sha256((ROOT / name).read_bytes()).hexdigest() == expected, name
    controls = []
    for row in saved['actual_witnesses']:
        source = row['initial_digits_low_first']
        value = sum(digit * BASE**i for i, digit in enumerate(source))
        image = q(value, len(source))
        assert image is not None
        expected = row['records'][1]
        assert image == (expected['value'], expected['width'])
        control = head_exit(*image)
        assert control['exit_map'] == row['first_head_change_time'] - 1
        for actual, prior in zip(control['states'], row['records'][1:]):
            assert (actual['value'], actual['width'], list(actual['radial_profile'])) == (
                prior['value'], prior['width'], prior['radial_profile'])
        control['initial_source_second_pair'] = row['initial_second_pair']
        control['actual_image_provenance'] = 'first Q image of the saved finite witness'
        controls.append(control)
    assert [row['exit_map'] for row in controls] == [11, 14, 13, 12]
    return controls


def main():
    certificate = graph_certificate()
    boundary = small_width_controls()
    witnesses = saved_actual_image_controls()
    sources = (SCRIPT, PAPER, 'docs/auxiliary-growth-returns.md',
               'docs/odd-summary-dwell-and-head-trap.md',
               'docs/odd-kernel-head-provenance.md',
               'docs/critical-prefix-entry-languages.md', WITNESSES)
    report = {
        'status': 'base19_finite_head_exit_verified',
        'base': BASE,
        'standard_library_only': True,
        'graph_rebuilt_from_raw_two_addition_columns': True,
        'all_terminal_raw_states_accept': True,
        'producer_or_summary_api_imported': False,
        'certificate': certificate,
        'actual_Q_image_premise_required_for_no_stationary_inheritance': True,
        'missing_stationary_prefix_is_forward_invariant_for_actual_images': True,
        'minimum_actual_image_width_with_head16': 4,
        'head_exit_map_bound_at_width_at_least10': 27,
        'head_exit_map_bound_at_all_eligible_widths': 33,
        'first_changed_head': 15,
        'head_exit_bounds_claimed_optimal': False,
        'infinite_orbit_Z_return_gap_bound_after_time_two': 38,
        'infinite_orbit_Z_return_gap_bound_after_width_at_least10': 32,
        'return_gap_requires_a_prior_actual_Z_visit': True,
        'return_gap_bounds_claimed_optimal': False,
        'finite_head_exit_claimed_to_terminate_Q': False,
        'universal_Q_termination_or_ordinary_Lychrel_existence_claimed': False,
        'small_width_controls': boundary,
        'saved_actual_image_controls': witnesses,
        'source_sha256': {name: sha256((ROOT / name).read_bytes()).hexdigest()
                          for name in sources},
    }
    (ROOT / REPORT).write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'status': report['status'], 'layers': [{key: row[key]
        for key in ('radius', 'vertex_count', 'edge_count', 'survivor_count',
                    'strict_pruning_rounds')} for row in certificate['layers']],
        'head_exit_bounds': [27, 33], 'Z_return_gap_bounds': [32, 38]}))


if __name__ == '__main__':
    main()
