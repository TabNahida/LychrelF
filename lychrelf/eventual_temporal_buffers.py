"""Two-phase radial buffers with a finite prefix and a periodic tail."""
from .temporal_plateau_buffers import temporal_graph, row_edges
from itertools import product
from .radial_plateau import radial_step

SPECS = [{'base': 19,
  'offset': 17,
  'period': 3,
  'words': [[16, 27, 27, 19, 21, 27, 15, 13, 22, 21, 12, 11, 8, 12, 23, 13, 36, 20, 13, 27],
            [16, 33, 35, 20, 8, 23, 30, 22, 16, 12, 12, 11, 20, 23, 15, 18, 27, 20, 13, 27]],
  'losses': [1, 2]},
 {'base': 24,
  'offset': 3,
  'period': 8,
  'words': [[21, 34, 35, 38, 36, 30, 18, 26, 37, 21, 24], [21, 42, 22, 8, 10, 16, 28, 20, 9, 25, 22]],
  'losses': [1, 1]},
 {'base': 25,
  'offset': 13,
  'period': 7,
  'words': [[22, 28, 17, 13, 6, 14, 26, 41, 17, 27, 10, 17, 36, 42, 33, 24, 28, 22, 23, 36],
            [22, 28, 17, 13, 14, 17, 8, 12, 21, 16, 25, 32, 34, 35, 30, 18, 7, 28, 44, 46]],
  'losses': [2, 1]},
 {'base': 26,
  'offset': 3,
  'period': 11,
  'words': [[7, 21, 26, 20, 12, 16, 24, 31, 28, 10, 19, 19, 15, 26],
            [15, 33, 18, 16, 40, 31, 31, 35, 16, 26, 34, 26, 19, 6]],
  'losses': [1, 1]},
 {'base': 29,
  'offset': 7,
  'period': 6,
  'words': [[26, 41, 16, 14, 33, 34, 34, 32, 28, 32, 36, 48, 48],
            [26, 50, 29, 6, 10, 21, 24, 20, 8, 8, 24, 28, 24]],
  'losses': [2, 2]},
 {'base': 35,
  'offset': 3,
  'period': 36,
  'words': [[10,
             17,
             9,
             32,
             61,
             56,
             53,
             56,
             52,
             36,
             39,
             30,
             4,
             27,
             47,
             33,
             30,
             45,
             56,
             63,
             52,
             49,
             50,
             29,
             14,
             14,
             12,
             6,
             13,
             36,
             35,
             29,
             45,
             57,
             60,
             48,
             31,
             34,
             26],
            [21,
             55,
             52,
             49,
             50,
             29,
             14,
             14,
             12,
             6,
             13,
             36,
             35,
             29,
             45,
             57,
             60,
             48,
             31,
             34,
             26,
             32,
             61,
             56,
             53,
             56,
             52,
             36,
             39,
             30,
             4,
             27,
             47,
             33,
             30,
             45,
             56,
             63,
             52]],
  'losses': [2, 2]}]


def base19_center_probe():
    """Exhaust every radial center through width six at exactly two tail copies."""
    spec = SPECS[0]
    source = ray_prefix(spec, 0, 23)
    target = ray_prefix(spec, 0, 26)
    rows = []
    for width in range(7):
        checked, transitions = 0, []
        for pairs in product(range(37), repeat=width//2):
            for middle in (range(0, 37, 2) if width % 2 else (None,)):
                center = pairs+(() if middle is None else (middle,))
                radial, current_width = source+center, 46+width
                for _ in range(6):
                    result = radial_step(radial, current_width, 19)
                    if not result.continues:
                        break
                    radial, current_width = result.next_radial, current_width+1
                else:
                    if radial[:26] == target:
                        transitions.append([list(center), list(radial[26:])])
                checked += 1
        rows.append({'center_width': width, 'checked': checked,
                     'transition_count': len(transitions), 'transitions': transitions})
    return {'base': 19, 'phase': 0, 'input_tail_copies': 2,
            'output_tail_copies': 3, 'maps': 6, 'rows': rows,
            'all_tail_counts_asserted': False, 'termination_asserted': False}


def buffer_graph(spec, phase):
    """Retain all actual paths, including outputs that disagree with the ray."""
    base, words, offset = spec['base'], spec['words'], spec['offset']
    states = [(0, (1, 0, 0, h, h)) for h in (0, 1)]
    index, edges = {q: i for i, q in enumerate(states)}, []
    for source, (position, state) in enumerate(states):
        next_position = position+1 if position+1 < len(words[phase]) else offset
        for output, target in row_edges(base, state, words[phase][position]):
            key = next_position, target
            if key not in index:
                index[key] = len(states)
                states.append(key)
            edges.append((source, index[key], output))
    incorrect = [i for i, (a, _, output) in enumerate(edges)
                 if output != words[1-phase][states[a][0]]]
    following = [[] for _ in states]
    for source, target, _ in edges:
        following[source].append(target)
    ranks, active = {}, set()
    def height(source):
        if source in ranks:
            return ranks[source]
        if source in active:
            raise ValueError('an incorrect output can persist indefinitely')
        active.add(source)
        value = max([0]+[1+height(target) for target in following[source]])
        active.remove(source)
        ranks[source] = value
        return value
    maximum = max(height(edges[i][1]) for i in incorrect)
    assert maximum+1 == spec['losses'][phase]
    return {'base': base, 'temporal_phase': phase, 'preperiod': offset,
            'radial_period': spec['period'], 'input_word': words[phase],
            'output_word': words[1-phase], 'states': states, 'starts': [0, 1],
            'edges': edges, 'incorrect_output_edges': incorrect,
            'incorrect_continuation_ranks': [[q, ranks[q]] for q in sorted(ranks)],
            'maximum_pairs_after_incorrect_output': maximum,
            'prefix_pairs_lost_per_map': maximum+1, 'complete': True}


def ray_prefix(spec, phase, pairs):
    if type(phase) is not int or phase not in (0, 1):
        raise ValueError('temporal phase must be zero or one')
    if type(pairs) is not int or pairs < 0:
        raise ValueError('pair count must be a nonnegative integer')
    word, offset = spec['words'][phase], spec['offset']
    return tuple(word[i] if i < len(word) else word[offset+(i-offset) % spec['period']]
                 for i in range(pairs))


def guaranteed_maps(pairs, losses, phase=0):
    if type(pairs) is not int or pairs < 1 or type(phase) is not int or phase not in (0, 1):
        raise ValueError('positive integer pairs and phase zero or one required')
    if len(losses) != 2 or any(type(loss) is not int or loss < 1 for loss in losses):
        raise ValueError('two positive integer losses required')
    cycles, remainder = divmod(pairs-1, sum(losses))
    return 2*cycles+1+int(remainder >= losses[phase])


def build_certificate():
    graphs = [temporal_graph(base, 2) for base in range(3, 37)]
    assert all(g['complete'] for g in graphs)
    positive = [g['base'] for g in graphs if g['cyclic_vertices']]
    assert positive == [4, 10, 12, 16, 18, 19, 22, 24, 25, 26, 28, 29, 34, 35]
    return {'schema': 'eventual-temporal-buffers-v1', 'temporal_period': 2,
            'complete_two_phase_graphs': graphs, 'two_phase_ray_positive_bases': positive,
            'specifications': SPECS,
            'buffer_graphs': [buffer_graph(spec, phase) for spec in SPECS for phase in (0, 1)],
            'new_unbounded_finite_plateau_bases': [19, 24, 25, 26, 29, 35],
            'odd_bases_with_unbounded_finite_plateaus': [19, 25, 29, 35],
            'arbitrary_finite_centers_and_digit_splits': True,
            'temporal_period_one_excluded_in_new_bases': True,
            'one_fixed_finite_seed_infinite_survival_asserted': False,
            'ordinary_lychrel_existence_asserted': False,
            'all_odd_base_core_termination_asserted': False,
            'base19_center_probe': base19_center_probe(),
            'base19_growth_return_restriction': {
                'architecture': 'same phase head, same finite radial center, q additional tail triples after 6q maps',
                'tail_sum': 60, 'source_must_be_even': True,
                'q_divisible_by': 3, 'map_period_divisible_by': 18,
                'necessary_only': True},
            'finite_lifetime_controls': [
                {'base': base, 'tail_repetitions': [1, 2, 4, 8], 'phase': 0, 'center_digit': 0,
                 'lifetimes': lifetimes}
                for base, lifetimes in ((19, [91, 117, 165, 309]), (24, [113, 211, 341, 628]),
                    (25, [130, 216, 281, 464]), (26, [95, 234, 321, 665]),
                    (29, [85, 112, 206, 314]), (35, [334, 476, 857, 1535]))]}
