"""Three-phase radial buffers in base six, with bounded inward ambiguity."""
from collections import deque
from functools import lru_cache
from itertools import product
from .binary_overflow_schedule import component_certificate
from .stationary_plateau_buffers import transitions

PATTERNS = (
    (1, 0, 9, 3, 0, 1, 5, 6, 6, 7, 7, 9, 10, 9, 6, 7, 10, 10, 6, 3, 3, 4, 2, 6),
    (3, 4, 2, 3, 2, 3, 8, 6, 3, 6, 8, 7, 8, 8, 5, 6, 9, 10, 6, 3, 3, 4, 2, 6),
    (2, 5, 7, 5, 5, 6, 1, 7, 4, 4, 2, 5, 5, 2, 1, 2, 5, 8, 6, 3, 3, 4, 2, 6),
)
LOSSES = (2, 2, 3)
STATE_CAP = 100000


@lru_cache(None)
def row_edges(base, state, symbol):
    return tuple(transitions(base, state, symbol))


def temporal_graph(base, period, state_cap=STATE_CAP):
    """Exact necessary relation for a radial ray fixed after period maps."""
    starts = list(product([(1, 0, 0, h, h) for h in (0, 1)], repeat=period))
    states, index, edges = starts[:], {s: i for i, s in enumerate(starts)}, []
    for state in states:
        for initial_symbol in range(2*base-1):
            paths = [(initial_symbol, (), ())]
            for phase in range(period):
                paths = [(output, targets+(target,), symbols+(symbol,))
                         for symbol, targets, symbols in paths
                         for output, target in row_edges(base, state[phase], symbol)]
            for output, target, symbols in paths:
                if output != initial_symbol:
                    continue
                if target not in index:
                    if len(states) == state_cap:
                        return {'base': base, 'period': period, 'status': 'state_cap_incomplete',
                                'state_cap': state_cap, 'states_reached': len(states),
                                'edges_recorded': len(edges), 'complete': False}
                    index[target] = len(states)
                    states.append(target)
                edges.append((index[state], index[target], symbols))
    components, ranks, retained, _ = component_certificate(len(states), [(a, z) for a, z, _ in edges])
    return {'base': base, 'period': period, 'status': 'complete', 'complete': True,
            'state_cap': state_cap, 'states': states, 'starts': list(range(len(starts))), 'edges': edges,
            'components': components, 'component_ranks': ranks, 'cyclic_vertices': retained}


def buffer_graph(phase):
    incoming, outgoing = PATTERNS[phase], PATTERNS[(phase+1) % 3]
    states = [(0, (1, 0, 0, h, h)) for h in (0, 1)]
    index, edges = {s: i for i, s in enumerate(states)}, []
    for radial_phase, state in states:
        for output, target in row_edges(6, state, incoming[radial_phase]):
            key = (radial_phase+1) % len(incoming), target
            if key not in index:
                index[key] = len(states)
                states.append(key)
            edges.append((index[radial_phase, state], index[key], output))
    wrong = [i for i, (source, _, output) in enumerate(edges)
             if output != outgoing[states[source][0]]]
    adjacency = [[] for _ in states]
    for source, target, _ in edges:
        adjacency[source].append(target)
    ranks, active = {}, set()
    def rank(source):
        if source in ranks:
            return ranks[source]
        assert source not in active, 'incorrect output can persist on a cycle'
        active.add(source)
        ranks[source] = max([0]+[1+rank(target) for target in adjacency[source]])
        active.remove(source)
        return ranks[source]
    maximum = max(rank(edges[i][1]) for i in wrong)
    assert maximum+1 == LOSSES[phase]
    return {'base': 6, 'temporal_phase': phase, 'input_pattern': incoming, 'output_pattern': outgoing,
            'states': states, 'starts': [0, 1], 'edges': edges,
            'incorrect_output_edges': wrong,
            'incorrect_continuation_ranks': [[state, ranks[state]] for state in sorted(ranks)],
            'maximum_pairs_after_incorrect_output': maximum,
            'prefix_pairs_lost_per_map': maximum+1}


def guaranteed_maps(pairs, phase=0):
    """Exact duration supplied by cyclic losses (2,2,3), excluding center help."""
    if type(pairs) is not int or pairs < 1 or type(phase) is not int or phase not in range(3):
        raise ValueError('positive integer pair count and phase 0, 1, or 2 required')
    cycles, remaining = divmod(pairs-1, 7)
    return (3*cycles+1+int(remaining >= LOSSES[phase])
            +int(remaining >= LOSSES[phase]+LOSSES[(phase+1) % 3]))


def build_certificate():
    obstruction = temporal_graph(6, 2)
    assert obstruction['complete'] and not obstruction['cyclic_vertices']
    return {'schema': 'temporal-plateau-buffers-v1', 'base': 6, 'temporal_period': 3,
            'radial_period': 24, 'patterns': PATTERNS, 'losses': LOSSES,
            'two_phase_obstruction': obstruction,
            'buffer_graphs': [buffer_graph(phase) for phase in range(3)],
            'seven_pairs_per_three_maps': True, 'arbitrary_finite_center_allowed': True,
            'unbounded_finite_plateau_proved': True,
            'one_fixed_finite_seed_infinite_survival_asserted': False,
            'ordinary_lychrel_existence_asserted': False,
            'higher_period_diagnostics_used_as_proof': False,
            'finite_lifetime_controls': [
                {'pairs': pairs, 'phase': 0, 'center_digits': [0], 'canonical_split': True,
                 'successful_plateau_maps': lifetime}
                for pairs, lifetime in ((24, 116), (48, 209), (72, 296), (96, 401), (120, 500))]}
