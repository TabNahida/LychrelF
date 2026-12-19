"""An all-radius integer potential for retained-width base-four P prefixes.

The potential bounds changes and forbidden-prefix observations. It does
not bound the time at which a change occurs or decide P survival.
"""
from functools import lru_cache
from hashlib import sha256
import json

from lychrelf.quaternary_temporal_limits import CLASSES, LOOP_CLASSES, column_edges

FOLLOWING = {(name, symbol): following for name, symbol, following in LOOP_CLASSES}
RELATIONS = {
    name: tuple(sorted({(symbol, output) for q in states for symbol in range(7)
                        for output, _ in column_edges(q, symbol)}))
    for name, states in CLASSES.items()
}


def symbolic_envelopes():
    """Pareto frontiers of exact weighted symbol paths, for arbitrary child bounds."""
    names = tuple(CLASSES)
    result = {}
    for name, edges in RELATIONS.items():
        vectors = set()

        def visit(path):
            vector = [len(path)-1]+[0]*len(names)
            for symbol in path:
                following = FOLLOWING.get((name, symbol))
                if following is not None:
                    vector[1+names.index(following)] += 1
            vectors.add(tuple(vector))
            for source, target in edges:
                if source == path[-1] and target != source:
                    assert target not in path
                    visit(path+(target,))

        for symbol in range(7):
            visit((symbol,))
        result[name] = sorted(v for v in vectors if not any(
            v != w and all(a <= b for a, b in zip(v, w)) for w in vectors))
    return {'coefficient_order': ['constant']+list(names), 'frontiers': result}


@lru_cache(None)
def rank_tables(radius):
    """Return exact weighted-DAG envelopes, without enumerating 7**radius words."""
    if radius < 0:
        raise ValueError('radius must be nonnegative')
    if radius == 0:
        return {name: (0, (0,)*7) for name in CLASSES}
    previous = rank_tables(radius-1)
    result = {}
    for name, edges in RELATIONS.items():
        weights = [previous[FOLLOWING[name, s]][0] if (name, s) in FOLLOWING else 0
                   for s in range(7)]

        @lru_cache(None)
        def remaining(symbol):
            return max([0]+[1+weights[target]+remaining(target)
                            for source, target in edges if source == symbol and target != symbol])

        offsets = tuple(remaining(s) for s in range(7))
        result[name] = max(a+b for a, b in zip(offsets, weights)), offsets
    return result


def potential(word, name='R'):
    """Potential of any radial prefix, including prefixes with no finite center."""
    if name not in CLASSES or any(type(s) is not int or not 0 <= s <= 6 for s in word):
        raise ValueError('invalid radial prefix or class')
    total, radius = 0, len(word)
    for symbol in word:
        total += rank_tables(radius)[name][1][symbol]
        if (name, symbol) not in FOLLOWING:
            break
        name = FOLLOWING[name, symbol]
        radius -= 1
    return total


def decode(code, radius):
    word = [0]*radius
    for i in range(radius-1, -1, -1):
        code, word[i] = divmod(code, 7)
    assert code == 0
    return tuple(word)


def head_observation_bound(maximum_head, initial_width):
    """Count successful P sources containing a designated 44 after <=L pairs."""
    if maximum_head < 0 or initial_width < 0:
        raise ValueError('head and width must be nonnegative')
    radius = maximum_head+2
    return rank_tables(radius)['R'][0]+max(0, 2*radius-initial_width)


def prefix_controls(maximum_radius=5):
    paths = {(q, 0, 0) for q in CLASSES['R']}
    result = []
    for radius in range(1, maximum_radius+1):
        paths = {(target, 7*source+s, 7*output+t)
                 for q, source, output in paths for s in range(7)
                 for t, target in column_edges(q, s)}
        edges = sorted({(source, target) for _, source, target in paths})
        values = [potential(decode(code, radius)) for code in range(7**radius)]
        decreases = [values[source]-values[target] for source, target in edges if source != target]
        assert min(decreases) >= 1
        assert all(4 != a or 4 != b for source, target in edges if source == target
                   for a, b in zip(decode(source, radius), decode(source, radius)[1:]))
        result.append({'radius': radius, 'edges': len(edges), 'terminal_paths': len(paths),
                       'minimum_strict_decrease': min(decreases),
                       'maximum_potential': max(values),
                       'edges_digest': sha256(json.dumps(edges, separators=(',', ':')).encode()).hexdigest(),
                       'potentials_digest': sha256(json.dumps(values, separators=(',', ':')).encode()).hexdigest()})
    return result


def reverse(value, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, 4)
        result = 4*result+digit
    assert value == 0
    return result


def delayed_change_controls():
    rows = []
    for k in range(1, 9):
        word = '001'*k+'2'+'312'*k
        value, width, time, previous = int(word, 4), len(word), 0, 2
        changes = []
        while True:
            middle = value+reverse(value, width)+1
            if middle >= 4**width:
                break
            value = middle+reverse(middle, width)
            width += 1
            time += 1
            outer = value//4**(width-1)+value%4
            if outer != previous:
                changes.append([time, previous, outer])
                previous = outer
        rows.append({'k': k, 'initial_width': len(word), 'successful_maps': time,
                     'outer_symbol_changes': changes})
    return rows


def build_certificate():
    local = []
    for name, states in CLASSES.items():
        rows = sorted((q, s, t, target) for q in states for s in range(7)
                      for t, target in column_edges(q, s))
        local.append({'class': name, 'states': states, 'complete_edges': rows,
                      'symbol_edges': RELATIONS[name]})
    return {
        'schema': 'quaternary-temporal-potential-v1', 'base': 4, 'map': 'P',
        'all_radius_strict_prefix_potential': True,
        'uniform_bound_on_prefix_changes': True,
        'quantitative_moving_head_observation_bound': True,
        'finite_orbit_segments_covered': True,
        'uniform_stabilization_time_asserted': False,
        'all_unbounded_head_embeddings_excluded': False,
        'infinite_finite_P_seed_existence_asserted': False,
        'ordinary_lychrel_existence_or_nonexistence_asserted': False,
        'finite_controls_used_as_unbounded_proof': False,
        'local_classes': local, 'loop_class_transitions': LOOP_CLASSES,
        'symbolic_weighted_path_envelopes': symbolic_envelopes(),
        'weighted_rank_tables': [
            {'radius': radius, 'classes': {name: {'bound': bound, 'offsets': offsets}
                                          for name, (bound, offsets) in rank_tables(radius).items()}}
            for radius in range(65)],
        'root_bound_recurrence': {'A_0': 0, 'A_1': 3, 'A_2': 7, 'A_3': 9,
                                 'recurrence_start': 4, 'formula': 'A_r=A_(r-1)+A_(r-3)+2'},
        'growth_bound': {'lambda_equation': 'lambda^3=lambda^2+1',
                         'lambda_interval': ['1.46557', '1.46558'],
                         'formula': 'A_r<=9*lambda^(r-2)-2 for r>=1'},
        'observation_bound': {'forbidden_pair': [4, 4], 'minimum_four_block_length': 2,
                              'source_map_must_be_defined': True,
                              'formula': 'N(L)<=A_(L+2)+max(0,2*L+4-m0)',
                              'short_width_allowance': 'max(0,2*L+4-m0)',
                              'terminal_state_additional_allowance': 1,
                              'monotone_head_lengths_required': False,
                              'selected_times_required_distinct': True},
        'finite_prefix_controls': prefix_controls(),
        'delayed_change_controls': delayed_change_controls(),
    }
