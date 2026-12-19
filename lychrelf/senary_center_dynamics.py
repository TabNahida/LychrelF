"""Exact whole-block padding and finite-center certificates in base six."""
from functools import lru_cache
import random
from .temporal_plateau_buffers import PATTERNS
from .stationary_plateau_buffers import transitions

TERMINAL_PREFIXES = ((3, 6, 5, 4), (3, 6, 5, 2))
STATE_CAP = 1000
PATH_CAP = 20000


def reversal(value, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, 6)
        result = 6*result+digit
    assert value == 0
    return result


def digit_string(value, width):
    assert 0 <= value < 6**width
    return ''.join(str(value//6**i % 6) for i in range(width-1, -1, -1))


def plateau(value, width):
    h = value+reversal(value, width)+1
    if h >= 6**width:
        return None
    return h+reversal(h, width), width+1


def radial_prefix(value, width, pairs):
    return tuple(value//6**i % 6+value//6**(width-1-i) % 6 for i in range(pairs))


def pad(pattern, center, center_width, rng=None):
    pairs, width = len(pattern), 2*len(pattern)+center_width
    value = center*6**pairs
    for i, symbol in enumerate(pattern):
        low = min(symbol, 5) if rng is None else rng.randint(max(0, symbol-5), min(symbol, 5))
        value += low*6**i+(symbol-low)*6**(width-1-i)
    return value, width


def block_constants(phase):
    pattern = PATTERNS[phase]
    width, power = len(pattern), 6**len(pattern)
    a = sum(s*6**i for i, s in enumerate(pattern))
    b = sum(s*6**(width-1-i) for i, s in enumerate(pattern))
    carry, alpha = divmod(a+1, power)
    d = alpha+reversal(b, width)
    q, remainder = divmod(b+reversal(alpha, width), 6)
    assert carry == 1 and b % 6 == remainder == 0
    assert d+6**(width-1) < power and q < power
    for overflow in (0, 1):
        low = d+overflow*6**(width-1)
        assert alpha+reversal(b+overflow, width) == low
        assert b+overflow+reversal(alpha, width) == 6*q+overflow
        sums = tuple(low//6**i % 6+q//6**(width-1-i) % 6 for i in range(width))
        assert sums == PATTERNS[(phase+1) % 3][:-1]+(6+overflow,)
    return {'phase': phase, 'width': width, 'A': a, 'B': b, 'alpha': alpha, 'D': d, 'Q': q,
            'alpha_digits': digit_string(alpha, width), 'B_digits': digit_string(b, width),
            'D_digits': digit_string(d, width), 'Q_digits': digit_string(q, width),
            'radial_polynomial_mod35': a % 35}


@lru_cache(None)
def carry_edges(state, symbol):
    return tuple(transitions(6, state, symbol))


def boundary_paths(word, path_cap=PATH_CAP):
    paths = {((1, 0, 0, high, high), ()) for high in (0, 1)}
    counts = [len(paths)]
    for symbol in word:
        paths = {(target, output+(emitted,)) for state, output in paths
                 for emitted, target in carry_edges(state, symbol)}
        if len(paths) > path_cap:
            raise RuntimeError('boundary path cap reached; result incomplete')
        counts.append(len(paths))
    return paths, counts


def block_profiles(phase):
    paths, counts = boundary_paths(PATTERNS[phase])
    return {'phase': phase, 'depth_counts': counts,
            'profiles': [{'state': state, 'output': output} for state, output in sorted(paths)]}


def terminal_graph(start, state_cap=STATE_CAP):
    states = [tuple(start)]
    index, edges = {tuple(start): 0}, []
    for word in states:
        outputs = sorted({output for _, output in boundary_paths(word)[0]})
        for output in outputs:
            if output not in index:
                if len(states) >= state_cap:
                    return {'start': start, 'status': 'state_cap_incomplete', 'complete': False,
                            'state_cap': state_cap, 'states_reached': len(states),
                            'edges_recorded': len(edges)}
                index[output] = len(states)
                states.append(output)
            edges.append((index[word], index[output]))
    adjacency = [[] for _ in states]
    for source, target in edges:
        adjacency[source].append(target)
    ranks, active = {}, set()
    def rank(source):
        if source in ranks:
            return ranks[source]
        assert source not in active, 'terminal relation contains a cycle'
        active.add(source)
        ranks[source] = max([0]+[1+rank(target) for target in adjacency[source]])
        active.remove(source)
        return ranks[source]
    for source in range(len(states)):
        rank(source)
    return {'start': start, 'status': 'complete_acyclic', 'complete': True,
            'state_cap': state_cap, 'states': states, 'edges': edges,
            'ranks': [ranks[i] for i in range(len(states))],
            'maximum_successful_maps': ranks[0]}


def context_failure_witness():
    phase, protected = 0, 61
    defect = (7, 2, 4, 8)
    word = tuple(PATTERNS[phase][i % 24] for i in range(protected))+defect
    paths, _ = boundary_paths(word)
    result = plateau(*pad(word, 0, 0))
    assert result is not None
    output = radial_prefix(*result, len(word))
    first = next(i for i, s in enumerate(output) if s != PATTERNS[1][i % 24])
    assert first == 62 and any(sums == output for _, sums in paths)
    return {'input_phase': phase, 'input_protected_pairs': protected,
            'input_defect_window': defect, 'input_word': word,
            'canonical_center_width': 0, 'canonical_center_value': 0,
            'actual_output_word': output, 'output_first_mismatch': first,
            'known_output_pairs': len(word), 'remaining_known_pairs': len(word)-first,
            'fixed_four_pair_context_closed': False}


def padding_controls(max_width=6, random_count=3000):
    def check(phase, center, width, rng=None):
        value, total_width = pad(PATTERNS[phase], center, width, rng)
        result = plateau(value, total_width)
        assert result is not None
        output, output_width = result
        overflow, h = divmod(center+reversal(center, width)+1, 6**width)
        assert radial_prefix(output, output_width, 24) == PATTERNS[(phase+1) % 3][:-1]+(6+overflow,)
        assert output//6**24 % 6**(width+1) == h+reversal(h, width)+overflow*6**width
        return overflow
    exhaustive = []
    for width in range(max_width+1):
        counts = [0, 0]
        for center in range(6**width):
            for phase in range(3):
                counts[check(phase, center, width)] += 1
        exhaustive.append({'center_width': width, 'all_centers_all_phases': sum(counts),
                           'no_overflow': counts[0], 'overflow': counts[1]})
    rng, counts = random.Random(20261019), [0, 0]
    for _ in range(random_count):
        width = rng.randrange(129)
        center, phase = rng.randrange(6**width), rng.randrange(3)
        counts[check(phase, center, width, rng)] += 1
    return {'exhaustive_maximum_center_width': max_width, 'exhaustive': exhaustive,
            'exhaustive_total': sum(row['all_centers_all_phases'] for row in exhaustive),
            'random_arbitrary_split_controls': {'seed': 20261019, 'count': random_count,
                'maximum_center_width': 128, 'no_overflow': counts[0], 'overflow': counts[1]}}


def handoff_controls():
    rows = []
    for phase in range(3):
        value, width = pad(PATTERNS[phase], 0, 1)
        step, first = 0, None
        while (result := plateau(value, width)) is not None:
            if first is None and radial_prefix(value, width, 1)[0] != PATTERNS[(phase+step) % 3][0]:
                first = {'initial_phase': phase, 'arrival_time': step, 'width': width,
                         'current_phase': (phase+step) % 3,
                         'prefix': radial_prefix(value, width, 4)}
            value, width = result
            step += 1
            assert step < 500
        assert first is not None
        first['successful_maps_before_exit'] = step
        first['successful_maps_after_arrival'] = step-first['arrival_time']
        rows.append(first)
    return rows


def build_certificate(growth_search):
    return {'schema': 'senary-center-dynamics-v1', 'base': 6, 'radial_period': 24,
            'temporal_period': 3, 'patterns': PATTERNS,
            'all_finite_center_widths_including_zero': True,
            'all_legal_exterior_digit_splits': True,
            'two_branch_identity_proved': True,
            'growth_cycle_sufficient_for_infinite_compressed_plateau': True,
            'growth_cycle_found': False, 'canonical_family_termination_proved': False,
            'one_fixed_finite_seed_infinite_survival_asserted': False,
            'ordinary_lychrel_existence_asserted': False,
            'failed_abstractions_used_as_proof': False,
            'block_constants': [block_constants(phase) for phase in range(3)],
            'boundary_profiles': [block_profiles(phase) for phase in range(3)],
            'boundary_path_cap': PATH_CAP,
            'terminal_prefix_graphs': [terminal_graph(start) for start in TERMINAL_PREFIXES],
            'context_failure_witness': context_failure_witness(),
            'padding_controls': padding_controls(), 'handoff_controls': handoff_controls(),
            'growth_search': growth_search,
            'modular_filter': {'modulus': 35, 'odd_width_step_affine': [4, 2],
                'even_width_step_affine': [14, 7], 'odd_width_even_steps_affine': [21, 0],
                'even_width_even_steps_affine': [21, 30],
                'odd_center_growth_edge_affine': [21, 0],
                'odd_center_growth_cycle_required_divisor': 7,
                'even_center_radial_mod7_filter_asserted': False}}
