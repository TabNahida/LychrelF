"""Finite normalized dynamics for every finite-seed base-four Q orbit.

The all-width proof is in docs/quaternary-auxiliary-normalization.md.
This concerns the retained-width auxiliary map, not ordinary Lychrel numbers.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json

from .quaternary_auxiliary_defects import (
    ROOTS, accepts, close, decode, q_step, radial, realize, row_edges, word,
)


def normalize(value, width):
    """Remove every initial radial pair of sum two; keep the literal center."""
    pairs, _ = radial(value, width)
    count = 0
    while count < len(pairs) and pairs[count] == 2:
        count += 1
    inner_width = width-2*count
    return ((value//4**count) % 4**inner_width, inner_width), count


def radial_code(value, width):
    pairs, center = radial(value, width)
    return sum(s*7**i for i, s in enumerate(pairs))+(0 if center is None else center*7**len(pairs))


def state_bound(width):
    """Number of all radial words of widths zero through width."""
    if type(width) is not int or width < 0:
        raise ValueError('a nonnegative integer width is required')
    return sum(7**(n//2)*4**(n % 2) for n in range(width+1))


@lru_cache(None)
def prefix_graph():
    words = tuple(product(range(7), repeat=3))
    index = {word: i for i, word in enumerate(words)}
    paths, outgoing = [], [set() for _ in words]
    for source, symbols in enumerate(words):
        current = [(q, ()) for q in ROOTS]
        for symbol in symbols:
            current = [(target, outputs+(output,)) for state, outputs in current
                       for output, target in row_edges(state, symbol)]
        for state, outputs in current:
            target = index[outputs]
            paths.append((source, target, state))
            outgoing[source].add(target)
    live, ranks = set(range(len(words))), {}
    while True:
        removed = {i for i in live if not outgoing[i] & live}
        if not removed:
            break
        for i in removed:
            ranks[i] = max([0]+[1+ranks[target] for target in outgoing[i]])
        live -= removed
    return words, tuple(tuple(sorted(row)) for row in outgoing), tuple(sorted(live)), ranks, tuple(paths)


def image_prefix_certificate():
    current, seen, layers = frozenset(ROOTS), {}, []
    while current not in seen:
        seen[current] = len(layers)
        after_zero = frozenset(target for state in current for symbol in range(7)
                               for output, target in row_edges(state, symbol) if output == 0)
        next_one = frozenset(target for state in after_zero for symbol in range(7)
                             for output, target in row_edges(state, symbol) if output == 1)
        center_one = [(state, digit) for state in after_zero for digit in range(4) if close(state, digit) == 1]
        assert not next_one and not center_one
        layers.append({'after_twos': sorted(current), 'after_following_zero': sorted(after_zero),
                       'next_one_states': sorted(next_one), 'central_one_closures': center_one})
        current = frozenset(target for state in current for symbol in range(7)
                            for output, target in row_edges(state, symbol) if output == 2)
    return {'layers': layers, 'repeat_layer': seen[current], 'forbidden_image_prefix': '(2)^k (0,1), k>=0'}


def small_center_controls():
    rows = []
    for width in range(6):
        for code in range(7**(width//2)*4**(width % 2)):
            pairs, middle = decode(code, width)
            if pairs[:1] == (2,) or pairs[:2] == (0, 1):
                continue
            source = realize(pairs, middle)
            state, elapsed = source, 0
            while not accepts(*radial(*state)):
                following = q_step(*state)
                if following is None:
                    outcome = 'finite'
                    break
                state, elapsed = following, elapsed+1
                assert elapsed <= 8
            else:
                outcome = 'growth_language'
            row = {'width': width, 'code': code, 'outcome': outcome, 'successful_maps_to_endpoint': elapsed}
            if outcome == 'growth_language':
                state = q_step(*q_step(*source))
                center, removed = normalize(*state)
                assert center[1] <= width
                row.update(two_map_value=state[0], two_map_width=state[1],
                           normalized_width=center[1], removed_pairs=removed)
            rows.append(row)
    return rows


def decide(value, width):
    """Decide finite versus infinite Q survival, without an iteration cutoff.

    A cycle gives a sufficient exact growth certificate. Rejecting a width
    increase is justified by the image restriction and the prefix graph.
    """
    first = q_step(value, width)
    if first is None:
        return {'outcome': 'finite', 'reason': 'initial_domain_failure', 'nodes': [], 'initial_removed_pairs': 0}
    current, initial_removed = normalize(*first)
    maximum_width, seen, nodes = current[1], {}, []
    while True:
        key = (current[1], radial_code(*current))
        if key in seen:
            start = seen[key]
            return {'outcome': 'infinite', 'reason': 'normalized_cycle', 'nodes': nodes,
                    'initial_removed_pairs': initial_removed, 'maximum_normalized_width': maximum_width,
                    'cycle_start': start, 'cycle_period_in_two_map_blocks': len(nodes)-start,
                    'state_space_bound': state_bound(maximum_width)}
        seen[key] = len(nodes)
        row = {'value': current[0], 'width': current[1], 'radial_code': key[1]}
        nodes.append(row)
        intermediate = q_step(*current)
        following = None if intermediate is None else q_step(*intermediate)
        if following is None:
            return {'outcome': 'finite', 'reason': 'normalized_domain_failure', 'nodes': nodes,
                    'initial_removed_pairs': initial_removed, 'maximum_normalized_width': maximum_width,
                    'state_space_bound': state_bound(maximum_width)}
        normalized, removed = normalize(*following)
        row['removed_pairs_after_two_maps'] = removed
        if normalized[1] > current[1]:
            return {'outcome': 'finite', 'reason': 'normalized_width_increase', 'nodes': nodes,
                    'initial_removed_pairs': initial_removed, 'maximum_normalized_width': maximum_width,
                    'state_space_bound': state_bound(maximum_width), 'rejected_next_width': normalized[1]}
        current = normalized


def census(maximum_width=12):
    rows = []
    for width in range(maximum_width+1):
        outcomes, reasons, periods = Counter(), Counter(), Counter()
        digest = sha256()
        maximum_nodes = 0
        for code in range(7**(width//2)*4**(width % 2)):
            result = decide(*realize(*decode(code, width)))
            digest.update((json.dumps([code, result], sort_keys=True, separators=(',', ':'))+'\n').encode())
            outcomes[result['outcome']] += 1
            reasons[result['reason']] += 1
            maximum_nodes = max(maximum_nodes, len(result['nodes']))
            if result['outcome'] == 'infinite':
                periods[result['cycle_period_in_two_map_blocks']] += 1
        rows.append({'width': width, 'radial_sources': sum(outcomes.values()),
                     'outcomes': dict(outcomes), 'reasons': dict(reasons),
                     'cycle_period_counts': dict(periods), 'maximum_decision_nodes': maximum_nodes,
                     'all_decisions_sha256': digest.hexdigest()})
    return rows


def delayed_example():
    width, code = 17, 18759657
    source = realize(*decode(code, width))
    orbit, current = [], source
    while True:
        entry = accepts(*radial(*current))
        orbit.append({'value': current[0], 'width': current[1], 'word': word(*current), 'in_growth_language': entry})
        if entry:
            break
        current = q_step(*current)
        assert current is not None and len(orbit) < 20
    assert len(orbit)-1 == 10
    return {'source_width': width, 'source_radial_code': code, 'orbit': orbit,
            'first_growth_language_entry': 10, 'decision': decide(*source)}


def build_certificate():
    words, outgoing, live, ranks, paths = prefix_graph()
    allowed = [i for i in live if words[i][:2] != (0, 1)]
    for source in allowed:
        for middle in set(outgoing[source]) & set(live):
            for target in set(outgoing[middle]) & set(live):
                assert words[target][0] == 2
    return {
        'schema': 'quaternary-auxiliary-normalization-v1', 'base': 4, 'map': 'Q',
        'all_finite_seed_survival_decidable': True,
        'every_infinite_orbit_eventually_periodic_radial_growth': True,
        'every_infinite_orbit_enters_two_map_growth_language_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'finite_padding_lifetime_excess_bound': '2*k',
        'normalized_width_bound': 'source_width+1 after the first Q map',
        'prefix_graph': {'words': words, 'outgoing': outgoing, 'live': live,
                         'dead_ranks': sorted(ranks.items()), 'carry_paths': paths,
                         'maximum_dead_rank': max(ranks.values())},
        'image_prefix': image_prefix_certificate(), 'small_centers': small_center_controls(),
        'census': census(), 'delayed_entry_example': delayed_example(),
    }
