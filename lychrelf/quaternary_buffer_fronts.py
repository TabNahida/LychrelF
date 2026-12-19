"""Finite defect graphs prove termination of the explicit quaternary buffers.

Only the family (001)^k 2 (312)^k is classified. Arbitrary finite
quaternary plateaus and an exact lifetime formula remain unresolved.
"""

from .radial_plateau import radial_step, radial_sums
from .stationary_plateau_buffers import transitions

PATTERN = (2, 1, 4)
STATE_CAP = 1000
PATH_CAP = 20000


def prefix_paths(word):
    """Keep every boundary carry path and all its emitted radial sums."""
    paths = {((1, 0, 0, carry, carry), ()) for carry in (0, 1)}
    for symbol in word:
        paths = {(target, output+(emitted,))
                 for state, output in paths
                 for emitted, target in transitions(4, state, symbol)}
        if len(paths) > PATH_CAP:
            raise RuntimeError("the unchanged boundary-path cap was reached")
    return paths


def dag_ranks(count, edges):
    """Exact maximum remaining edge counts; reject any directed cycle."""
    outgoing = [[] for _ in range(count)]
    for source, target in edges:
        outgoing[source].append(target)
    ranks, active = {}, set()

    def visit(source):
        if source in ranks:
            return ranks[source]
        if source in active:
            raise ValueError("a directed cycle prevents a finite rank")
        active.add(source)
        ranks[source] = max((visit(target)+1 for target in outgoing[source]), default=0)
        active.remove(source)
        return ranks[source]

    return [visit(source) for source in range(count)]


def boundary_profiles():
    profiles = []
    for pairs in range(1, 7):
        word = tuple(PATTERN[i % 3] for i in range(pairs))
        paths = prefix_paths(word)
        assert all(output[:-1] == word[:-1] for _, output in paths)
        profile = sorted({(state, output[-1]) for state, output in paths})
        profiles.append({'pairs': pairs, 'forced_output_prefix': word[:-1],
                         'state_and_last_output': profile})
    assert all(profiles[i]['state_and_last_output'] == profiles[i+3]['state_and_last_output']
               for i in range(3))
    return profiles


def front_graph():
    states = [(0, (3, 3, 1, 1))]
    index = {states[0]: 0}
    edges = []
    for source, (phase, defect) in enumerate(states):
        radius = 6+phase
        word = tuple(PATTERN[i % 3] for i in range(radius))+defect
        following = set()
        for _, output in prefix_paths(word):
            mismatch = next((i for i, s in enumerate(output) if s != PATTERN[i % 3]), len(output))
            decrease = radius-mismatch
            assert decrease in (0, 1)
            target = mismatch % 3, output[mismatch:mismatch+4]
            assert len(target[1]) == 4
            following.add((target, decrease))
        for target, decrease in sorted(following):
            if target not in index:
                if len(states) >= STATE_CAP:
                    raise RuntimeError("the unchanged front-state cap was reached")
                index[target] = len(states)
                states.append(target)
            edges.append((source, index[target], decrease))
    ranks = dag_ranks(len(states), [(a, z) for a, z, decrease in edges if decrease == 0])
    assert max(ranks) == 2
    return {'states': states, 'starts': [0], 'edges': edges,
            'zero_decrease_ranks': ranks, 'maximum_zero_decrease_path': 2,
            'tracked_defect_pairs': 4, 'representative_radius': '6 + phase',
            'complete': True}


def terminal_graph(front):
    states = sorted({word for phase, word in front['states'] if phase == 0})
    starts = list(range(len(states)))
    index = {word: i for i, word in enumerate(states)}
    edges = []
    for source, word in enumerate(states):
        for output in sorted({out for _, out in prefix_paths(word)}):
            if output not in index:
                if len(states) >= STATE_CAP:
                    raise RuntimeError("the unchanged terminal-state cap was reached")
                index[output] = len(states)
                states.append(output)
            edges.append((source, index[output]))
    ranks = dag_ranks(len(states), edges)
    assert max(ranks) == 1
    return {'states': states, 'starts': starts, 'edges': edges,
            'ranks': ranks, 'maximum_successful_maps': 1, 'complete': True}


def seed_word(repetitions):
    if type(repetitions) is not int or repetitions < 1:
        raise ValueError("a positive integer repetition count is required")
    return tuple(map(int, ('001'*repetitions+'2'+'312'*repetitions)[::-1]))


def initialization_trace():
    word = seed_word(7)
    width, radial = len(word), radial_sums(word)
    trace = [{'width': width, 'radial': radial}]
    for _ in range(52):
        assert radial[0] == 2
        step = radial_step(radial, width, 4)
        assert step.continues
        width, radial = width+1, step.next_radial
        trace.append({'width': width, 'radial': radial})
    assert width == 95 and radial[:4] == (3, 3, 1, 1)
    return trace


def seed_lifetime(repetitions):
    word = seed_word(repetitions)
    width, radial, steps = len(word), radial_sums(word), 0
    while True:
        result = radial_step(radial, width, 4)
        if not result.continues:
            return steps
        width, radial, steps = width+1, result.next_radial, steps+1
        if steps >= 1024:
            raise RuntimeError("finite lifetime control reached its unchanged cap")


def build_certificate():
    front = front_graph()
    return {'schema': 'quaternary-buffer-fronts-v1', 'base': 4,
            'state_cap': STATE_CAP, 'path_cap': PATH_CAP,
            'stationary_pattern': PATTERN, 'boundary_profiles': boundary_profiles(),
            'front_graph': front, 'terminal_graph': terminal_graph(front),
            'initialization': {'repetitions': 7, 'maps': 52, 'trace': initialization_trace()},
            'finite_seed_lifetimes': [[k, seed_lifetime(k)] for k in range(1, 9)],
            'upper_bound': {'minimum_repetitions': 7, 'slope': 9, 'intercept': -10,
                            'after_initialization_prefix': [3, -21],
                            'after_initialization_width': [6, 53],
                            'width_minus_twice_prefix': 95,
                            'further_maps_bound': '3*p+1'},
            'lower_bound': {'slope': 3, 'uses_frozen_stationary_buffer_theorem': True},
            'every_explicit_family_seed_eventually_exits': True,
            'every_finite_quaternary_plateau_terminates_asserted': False,
            'exact_lifetime_formula_asserted': False,
            'ordinary_lychrel_existence_asserted': False}
