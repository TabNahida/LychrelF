"""Exact temporal basin of the selected base-122 critical Q head.

Prefix languages are necessary relations until finite center closure is
applied. The package never promotes an unclosed path to an actual orbit.
"""
from collections import defaultdict, deque
from functools import lru_cache

from .critical_odd_growth import LanguageDAG
from .critical_head_defects import complete_constants
from .even_auxiliary_growth import q, pad, prefix
from .stationary_plateau_buffers import transitions

BASE = 122
HEAD = (119, 126, 111, 141, 82, 77, 88, 66, 109, 146, 72, 96,
        171, 144, 75, 91, 60)
DELAY_SOURCE = (1190360360018713543350468898807277482598139496746634995989821496116674739295, 38)


def words(dag, root, preceding=()):
    if root == 1:
        yield preceding
    else:
        for symbol, child in dag.nodes[root]:
            yield from words(dag, child, preceding+(symbol,))


def odd_finite_image(dag, root, source_width):
    """Exact full radial Q image of an odd-width finite radial language."""
    assert source_width % 2 == 1
    base = dag.base

    @lru_cache(None)
    def convert(states, remaining_pairs):
        choices = defaultdict(set)
        if remaining_pairs == 0:
            accepted = set()
            for (a, d, e, f, pending), node in states:
                for middle, child in dag.nodes[node]:
                    assert child == 1 and 0 <= middle < base
                    dd, first = divmod(2*middle+a, base)
                    ff, low = divmod(2*first+e, base)
                    if (dd, ff) == (d, f):
                        accepted.add(low+pending)
            return dag.node((symbol, 1) for symbol in accepted)
        for state, node in states:
            for symbol, child in dag.nodes[node]:
                for output, target in transitions(base, state, symbol):
                    choices[output].add((target, child))
        return dag.node((symbol, convert(tuple(sorted(targets)), remaining_pairs-1))
                        for symbol, targets in choices.items())

    return convert(tuple(((0, 0, 1, f, f), root) for f in (0, 1)), source_width//2)


def forward_prefix_scout(limit=100000):
    """A deliberately capped forward search, never used as a theorem."""
    @lru_cache(None)
    def local(state, symbol):
        return tuple(transitions(BASE, state, symbol))

    def images(word):
        states = {((0, 0, 1, f, f), ()) for f in (0, 1)}
        for symbol in word:
            states = {(target, out+(value,)) for state, out in states
                      for value, target in local(state, symbol)}
        return sorted({out for _, out in states})

    distance, queue = {HEAD: 0}, deque([HEAD])
    examined, edges, arrivals = 0, 0, []
    while queue and len(distance) < limit:
        word = queue.popleft()
        output = images(word)
        examined += 1
        edges += len(output)
        if word != HEAD and HEAD in output:
            arrivals.append(word)
        for target in output:
            if target not in distance:
                distance[target] = distance[word]+1
                queue.append(target)
    return {'state_cap': limit, 'discovered_states': len(distance),
            'expanded_states': examined, 'pending_states': len(queue),
            'expanded_edges': edges, 'maximum_discovery_depth': max(distance.values()),
            'nontrivial_arrivals_to_head_found': len(arrivals),
            'exhausted': not queue, 'used_as_a_nonreturn_proof': False}


def build_certificate():
    assert tuple(complete_constants(BASE)['pattern']) == HEAD
    dag = LanguageDAG(BASE)
    stationary = dag.singleton(HEAD)
    levels, basin, flags = [stationary], stationary, []
    while levels[-1]:
        preimage = dag.preimage(levels[-1])
        flags.append(dag.contains(preimage, HEAD))
        level = dag.difference(preimage, stationary)
        levels.append(level)
        basin = dag.union(basin, level)
    assert len(levels) == 6 and flags == [True, False, False, False, False]
    assert dag.preimage(basin) == basin
    boundary = dag.finite_preimage(basin, 33)
    lower_boundary = dag.finite_preimage(boundary, 32)
    assert lower_boundary == 0
    image = odd_finite_image(dag, boundary, 33)
    assert dag.finite_preimage(image, 33) == boundary
    image_words = list(words(dag, image))
    assert len(image_words) == 11
    traces, preimage_counts = [], []
    for word in image_words:
        source_language = dag.finite_preimage(dag.singleton(word), 33)
        preimage_counts.append(dag.count(source_language))
        assert source_language and dag.difference(source_language, boundary) == 0
        state = pad(word, 0, 0, BASE)
        states = [state]
        while dag.contains(basin, prefix(*state, len(HEAD), BASE)):
            assert prefix(*state, len(HEAD), BASE) != HEAD
            state = q(*state, BASE)
            assert state is not None
            states.append(state)
            assert len(states) <= 4
        assert all(prefix(*state, len(HEAD), BASE) != HEAD for state in states)
        traces.append({'initial_radial_word': word, 'states': states,
                       'maps_until_basin_exit': len(states)-1})
    delayed = [DELAY_SOURCE]
    for _ in range(4):
        delayed.append(q(*delayed[-1], BASE))
        assert delayed[-1] is not None
    assert prefix(*delayed[-1], len(HEAD), BASE) == HEAD
    assert all(prefix(*state, len(HEAD), BASE) != HEAD for state in delayed[:-1])
    nodes, ids = dag.export(levels+[basin, boundary, lower_boundary, image])
    return {'schema': 'base122-head-basin-v1', 'base': BASE, 'head': HEAD,
            'nodes': nodes, 'avoiding_roots': [ids[root] for root in levels],
            'avoiding_counts': [dag.count(root) for root in levels],
            'head_in_preimage': flags, 'maximum_entry_delay_at_width_at_least_34': 4,
            'basin_root': ids[basin], 'basin_word_count': dag.count(basin),
            'basin_node_count': dag.size(basin),
            'boundary_root': ids[boundary], 'boundary_width': 33,
            'boundary_count': dag.count(boundary), 'width32_preimage_root': ids[lower_boundary],
            'boundary_image_root': ids[image], 'boundary_image_words': image_words,
            'boundary_image_preimage_counts': preimage_counts, 'boundary_exit_traces': traces,
            'four_map_first_entry_witness': delayed,
            'proved_minimum_initial_width_for_any_head_occurrence': 34,
            'head_occurrence_times_form_one_interval': True,
            'infinitely_many_head_occurrences_reduce_to_raw_core_persistence': True,
            'all_Q_orbits_eventually_enter_the_head_asserted': False,
            'all_Q_orbits_terminate_asserted': False,
            'infinite_finite_Q_seed_asserted': False,
            'ordinary_lychrel_existence_asserted': False,
            'unclosed_prefix_paths_asserted_realizable': False}
