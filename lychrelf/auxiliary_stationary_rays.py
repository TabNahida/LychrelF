"""Stationary auxiliary-Q rays, exact padding, and buffers in every odd base.

The theorem is proved in docs/auxiliary-stationary-rays.md. Finite graphs
and literal arithmetic are reproducible controls, not a replacement for
the all-parameter argument. No infinite orbit of one finite seed is claimed.
"""

from .binary_overflow_schedule import component_certificate
from .stationary_arithmetic_classification import signed_powers
from .stationary_plateau_buffers import transitions

FLAGS = {'A': (0, 0, 1, 1), 'B': (0, 1, 1, 0),
         'C': (1, 0, 0, 1), 'D': (1, 1, 0, 0),
         'E': (0, 0, 1, 0), 'G': (1, 1, 0, 1)}


def check_base(base):
    if type(base) is not int or base < 3 or base % 2 == 0:
        raise ValueError('an odd integer base at least three is required')


def check_word(value, width, base):
    check_base(base)
    if type(width) is not int or width < 0:
        raise ValueError('a nonnegative retained width is required')
    if type(value) is not int or not 0 <= value < base**width:
        raise ValueError('the integer value must fit its retained width')


def reversal(value, width, base):
    check_word(value, width, base)
    output = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        output = base*output+digit
    return output


def q_step(value, width, base):
    """Q uses initial carries zero, then one, and retains every leading zero."""
    first = value+reversal(value, width, base)
    if first >= base**width:
        return None
    return first+reversal(first, width, base)+1, width+1


def positive_odd_base(base):
    check_base(base)
    return 5 not in signed_powers(2*base+7)


def odd_states(base):
    """The six live nontransient classes, indexed by modular coordinate."""
    check_base(base)
    half, modulus = base//2, 2*base+7
    result = {}
    for kind in FLAGS:
        pending_values = (range(half+1) if kind in ('A', 'C') else
                          range(half, base) if kind in ('B', 'D') else (half,))
        for pending in pending_values:
            state = FLAGS[kind]+(pending,)
            c, d, _, f, k = state
            coordinate = (k+(base+3)*c+d-f-base-1) % modulus
            assert coordinate not in result
            result[coordinate] = kind, state
    assert set(range(modulus))-set(result) == {0, base+3, base+4}
    return result


def modular_orbit(base):
    check_base(base)
    modulus, current, orbit = 2*base+7, base+6, []
    seen = set()
    while current not in seen:
        seen.add(current)
        orbit.append(current)
        current = -2*current % modulus
    assert current == base+6
    half = base//2
    encounters = [i for i, value in enumerate(orbit) if value in (half+2, 3*half+7)]
    return {'base': base, 'modulus': modulus, 'root_coordinate': base+6,
            'orbit': orbit, 'trap_indices': encounters,
            'positive': not encounters}


def fixed_graph(base):
    """Complete Q fixed-ray graph, including every dead alternative."""
    check_base(base)
    states = [(0, 0, 1, carry, carry) for carry in (0, 1)]
    index = {state: i for i, state in enumerate(states)}
    edges = []
    for state in states:
        for symbol in range(2*base-1):
            for output, target in transitions(base, state, symbol):
                if output != symbol:
                    continue
                if target not in index:
                    index[target] = len(states)
                    states.append(target)
                edges.append((index[state], index[target], symbol))
    components, ranks, retained, _ = component_certificate(
        len(states), [(a, z) for a, z, _ in edges])
    return {'base': base, 'states': states, 'starts': [0, 1], 'edges': edges,
            'components': components, 'component_ranks': ranks,
            'cyclic_vertices': retained, 'complete': True}


def root_cycle(base):
    if not positive_odd_base(base):
        raise ValueError('the odd base does not satisfy the Q stationary-ray criterion')
    states = odd_states(base)
    record = modular_orbit(base)
    assert record['positive']
    walk = []
    for coordinate in record['orbit']:
        kind, state = states[coordinate]
        target_coordinate = -2*coordinate % record['modulus']
        target_kind, target = states[target_coordinate]
        assert kind in ('A', 'B', 'C', 'D')
        symbol = base*(1+state[1])-state[4]-1-target[1]
        assert (symbol, target) in transitions(base, state, symbol)
        first_low = symbol+state[0]-base*target[0]
        first_high = symbol+target[1]-base*state[1]
        walk.append({'coordinate': coordinate, 'class': kind, 'state': state,
                     'input_symbol': symbol, 'target_coordinate': target_coordinate,
                     'target_class': target_kind, 'target_state': target,
                     'second_sum': first_low+first_high})
    assert walk[0]['state'] == (0, 0, 1, 1, 1)
    assert walk[-1]['target_state'] == walk[0]['state']
    assert walk[-1]['state'] == (1, 0, 0, 1, base//2)
    return walk


def buffer_graph(base, pattern):
    """Retain every output; a wrong output cannot consume the next input."""
    check_base(base)
    if not pattern or any(type(s) is not int or not 0 <= s <= 2*base-2 for s in pattern):
        raise ValueError('a nonempty legal radial pattern is required')
    states = [(0, (0, 0, 1, carry, carry)) for carry in (0, 1)]
    index = {state: i for i, state in enumerate(states)}
    edges = []
    for phase, state in states:
        for output, target in transitions(base, state, pattern[phase]):
            key = ((phase+1) % len(pattern), target)
            if key not in index:
                index[key] = len(states)
                states.append(key)
            edges.append((index[phase, state], index[key], output))
    outgoing = {source for source, _, _ in edges}
    bad = [i for i, (source, _, output) in enumerate(edges)
           if output != pattern[states[source][0]]]
    assert all(edges[i][1] not in outgoing for i in bad)
    assert pattern[0] <= base-2
    return {'base': base, 'pattern': pattern, 'states': states, 'starts': [0, 1],
            'edges': edges, 'incorrect_output_edges': bad, 'complete': True,
            'incorrect_outputs_have_no_next_input_edge': True,
            'prefix_pairs_lost_per_map': 1}


def padding_constants(base, pattern):
    """Normalized block constants proving the exact two-branch identity."""
    check_base(base)
    length = len(pattern)
    power = base**length
    low = sum(s*base**i for i, s in enumerate(pattern))
    high = sum(s*base**i for i, s in enumerate(reversed(pattern)))
    assert length > 0 and 0 <= low < power and 0 <= high < power
    carry, final_low = divmod(low+reversal(high, length, base)+1, power)
    final_high, center_digit = divmod(high+reversal(low, length, base), base)
    assert carry == 1 and center_digit == 0 and 0 <= final_high < power
    assert [final_low//base**i % base+final_high//base**(length-1-i) % base
            for i in range(length)] == list(pattern)
    assert high % base == base//2 and final_low < base**(length-1)
    return {'block_pairs': length, 'block_power': power, 'U': low, 'V': high,
            'D': final_low, 'J': final_high, 'low_second_carry': 1,
            'high_second_remainder': 0, 'last_pair_sum': base//2,
            'V_low_digit': base//2, 'D_high_digit': 0,
            'all_centers_and_splits': True, 'inner_overflow_adds_one_to_last_pair': True,
            'inner_domain_equivalence_asserted': False}


def positive_case(base):
    walk = root_cycle(base)
    pattern = [row['input_symbol'] for row in walk]
    return {'base': base, 'modulus': 2*base+7, 'root_cycle': walk, 'pattern': pattern,
            'padding': padding_constants(base, pattern),
            'buffer_graph': buffer_graph(base, pattern)}


def realize(pattern, center, width, base, mirrored=False):
    """An extreme split of the radial prefix around a literal center."""
    check_word(center, width, base)
    if any(type(s) is not int or not 0 <= s <= 2*base-2 for s in pattern):
        raise ValueError('every pair sum must lie in [0,2b-2]')
    length = len(pattern)
    value = center*base**length
    for i, symbol in enumerate(pattern):
        low, high = min(symbol, base-1), max(symbol-base+1, 0)
        if mirrored:
            low, high = high, low
        value += low*base**i+high*base**(width+2*length-1-i)
    return value, width+2*length


def radial_prefix(value, width, base, pairs):
    return [value//base**i % base+value//base**(width-1-i) % base for i in range(pairs)]


def literal_controls(bases=(5, 9, 13, 19, 29, 49)):
    """Finite controls of both branches, extreme splits, and full buffer bounds."""
    padding_count, branches, buffer_count, maps = 0, [0, 0], 0, 0
    for base in bases:
        pattern = [row['input_symbol'] for row in root_cycle(base)]
        length = len(pattern)
        for width in range(4):
            power = base**width
            for center in sorted({0, power//2, power-1}):
                e, h = divmod(center+reversal(center, width, base), power)
                expected_center = h+reversal(h, width, base)+1+e*power
                for mirrored in (False, True):
                    output, n = q_step(*realize(pattern, center, width, base, mirrored), base)
                    assert n == width+2*length+1
                    assert radial_prefix(output, n, base, length) == pattern[:-1]+[pattern[-1]+e]
                    assert output//base**length % base**(width+1) == expected_center
                    padding_count += 1
                    branches[e] += 1
            for pairs in (1, length, length+1):
                prefix = [pattern[i % length] for i in range(pairs)]
                value, n = realize(prefix, power-1, width, base, True)
                for elapsed in range(pairs):
                    assert radial_prefix(value, n, base, pairs-elapsed) == prefix[:pairs-elapsed]
                    result = q_step(value, n, base)
                    assert result is not None
                    value, n = result
                    maps += 1
                buffer_count += 1
    return {'bases': list(bases), 'center_widths': [0, 1, 2, 3],
            'padding_controls': padding_count, 'branch_counts': branches,
            'guaranteed_duration_inputs': buffer_count, 'guaranteed_maps_replayed': maps,
            'finite_controls_used_as_unbounded_proof': False}


def census(maximum_base=201):
    """Complete bounded graphs, saved separately from the all-base proof."""
    if type(maximum_base) is not int or maximum_base < 3:
        raise ValueError('an integer maximum base at least three is required')
    fixed, positive = [], []
    for base in range(3, maximum_base+1, 2):
        graph = fixed_graph(base)
        prediction = positive_odd_base(base)
        assert prediction == modular_orbit(base)['positive'] == bool(graph['cyclic_vertices'])
        fixed.append(graph)
        if prediction:
            positive.append(positive_case(base))
    return {'minimum_base': 3, 'maximum_base': maximum_base,
            'fixed_graphs': fixed, 'positive_cases': positive,
            'positive_bases': [case['base'] for case in positive],
            'finite_base_census_is_not_the_unbounded_proof': True}


def build_certificate():
    """Bind the unbounded theorem's scope to separately bounded evidence."""
    return {
        'schema': 'auxiliary-stationary-rays-v1',
        'all_odd_bases_classified': True,
        'all_finite_centers_two_branch_padding_identity': True,
        'arbitrary_center_one_pair_loss': True,
        'source_domain_equivalence_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'one_fixed_finite_seed_infinite_survival_asserted': False,
        'finite_census_used_as_all_base_proof': False,
        'criterion_modulus': '2b+7', 'criterion_excluded_signed_residue': 5,
        'ordinary_coordinate_multiplier': -2,
        'sufficient_progressions': [
            {'residue': 9, 'modulus': 10, 'obstruction_divisor': 5},
            {'residue': 5, 'modulus': 34, 'obstruction_divisor': 17},
            {'residue': 43, 'modulus': 62, 'obstruction_divisor': 31}],
        'modular_decisions': [modular_orbit(base) for base in range(3, 202, 2)],
        'finite_census': census(201), 'literal_controls': literal_controls(),
    }
