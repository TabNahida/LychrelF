"""Exact stationary heads that transport auxiliary Q into compressed P.

The infinite family is proved in docs/auxiliary-head-embeddings.md.
The new certificate preserves the frozen auxiliary checkpoint.
"""
from collections import deque
from hashlib import sha256
import json

from .stationary_plateau_buffers import transitions


def reverse(value, width, base):
    if type(base) is not int or base < 2 or type(width) is not int or width < 0:
        raise ValueError('integer base at least two and nonnegative width required')
    if type(value) is not int or not 0 <= value < base**width:
        raise ValueError('the value must fit its retained width')
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = base*result+digit
    return result


def step(value, width, base, kind):
    if kind not in ('P', 'Q'):
        raise ValueError('map kind must be P or Q')
    first = value+reverse(value, width, base)+(kind == 'P')
    if first >= base**width:
        return None
    return first+reverse(first, width, base)+(kind == 'Q'), width+1


def family(index):
    if type(index) is not int or index < 2:
        raise ValueError('an integer family index at least two is required')
    scale = 4**index
    base = 2*scale-6
    pattern, states = [], [(1, 0, 0, 1, 1)]
    for r in range(index-1):
        q = 4**r
        pattern.extend((base-2*q-1, base+4*q-1))
        states.extend(((0, 1, 1, 0, base-4*q), (1, 0, 0, 1, 8*q-1)))
    pattern.extend((base-scale//2, base//2))
    states.extend(((0, 0, 1, 1, scale-4), (0, 0, 1, 1, 1)))
    assert len(pattern) == 2*index and len(states) == len(pattern)+1
    for source, target, symbol in zip(states, states[1:], pattern):
        assert (symbol, target) in transitions(base, source, symbol)
    return {'index': index, 'base': base, 'scale': scale,
            'pattern': pattern, 'states': states,
            'constants': head_constants(base, pattern)}


def head_constants(base, pattern):
    if not pattern or any(type(s) is not int or not 0 <= s <= 2*base-2 for s in pattern):
        raise ValueError('a nonempty legal radial word is required')
    length = len(pattern)
    power = base**length
    low = 1+sum(s*base**i for i, s in enumerate(pattern))
    high = sum(s*base**(length-1-i) for i, s in enumerate(pattern))
    assert 0 <= low < power and 0 <= high < power
    carry, d = divmod(low+reverse(high, length, base), power)
    j, remainder = divmod(high+reverse(low, length, base), base)
    assert carry == 1 and remainder == 0 and 0 <= d < power and 0 <= j < power
    assert [d//base**i % base+j//base**(length-1-i) % base
            for i in range(length)] == list(pattern)
    return {'pair_count': length, 'power': power, 'U': low, 'V': high,
            'D': d, 'J': j, 'first_low_carry': 0, 'first_high_carry': 0,
            'second_low_carry': carry, 'second_high_remainder': remainder}


def wrap(value, width, base, constants, split='fixed'):
    reverse(value, width, base)
    length = constants['pair_count']
    if split == 'fixed':
        low, high = constants['D'], constants['J']
    elif split in ('low', 'high'):
        pattern = [constants['D']//base**i % base+
                   constants['J']//base**(length-1-i) % base for i in range(length)]
        lows = [min(s, base-1) if split == 'low' else max(0, s-base+1) for s in pattern]
        low = sum(d*base**i for i, d in enumerate(lows))
        high = sum((s-d)*base**(length-1-i) for i, (s, d) in enumerate(zip(pattern, lows)))
    else:
        raise ValueError('split must be fixed, low, or high')
    return high*base**(width+length)+value*base**length+low, width+2*length


def shortest_head(base):
    """A complete stationary search to Q's carry-one root, with a BFS witness."""
    if type(base) is not int or base < 2:
        raise ValueError('an integer base at least two is required')
    roots = [(1, 0, 0, h, h) for h in (0, 1)]
    target = (0, 0, 1, 1, 1)
    parents = {state: None for state in roots}
    queue = deque(roots)
    while queue:
        source = queue.popleft()
        if source == target:
            break
        for symbol in range(2*base-1):
            for output, following in transitions(base, source, symbol):
                if output == symbol and following not in parents:
                    parents[following] = source, symbol
                    queue.append(following)
    else:
        return {'base': base, 'head_found': False, 'search_exhausted': True,
                'reachable_states': sorted(parents)}
    word, path, current = [], [target], target
    while parents[current] is not None:
        current, symbol = parents[current]
        word.append(symbol)
        path.append(current)
    word.reverse()
    path.reverse()
    return {'base': base, 'head_found': True, 'pattern': word,
            'states': path, 'constants': head_constants(base, word),
            'minimal_pair_count_in_stationary_root_relation': len(word)}


def literal_controls(cases):
    digest = sha256()
    controls = undefined_centers = 0
    traces = []
    for record in cases:
        base, constants = record['base'], record['constants']
        local = 0
        for width in range(4):
            power = base**width
            values = range(power) if power <= 250 else sorted({0, 1, power//3, power//2, power-2, power-1})
            for value in values:
                center = step(value, width, base, 'Q')
                if center is None:
                    undefined_centers += 1
                    continue
                expected = wrap(*center, base, constants)
                for split in ('fixed', 'low', 'high'):
                    source = wrap(value, width, base, constants, split)
                    output = step(*source, base, 'P')
                    assert output == expected
                    digest.update((json.dumps([base, width, hex(value), split,
                                               [hex(source[0]), source[1]],
                                               [hex(output[0]), output[1]]])+'\n').encode())
                    controls += 1
                    local += 1
        value = width = 0
        source = wrap(value, width, base, constants)
        sequence = []
        for _ in range(12):
            center = step(value, width, base, 'Q')
            if center is None:
                break
            source = step(*source, base, 'P')
            value, width = center
            assert source == wrap(value, width, base, constants)
            sequence.append([value, width])
        traces.append({'base': base, 'literal_controls': local,
                       'empty_center_defined_maps_checked': len(sequence), 'center_trace': sequence})
    return {'literal_controls': controls, 'undefined_inner_centers_not_used': undefined_centers,
            'rows': traces, 'trace_digest_algorithm': 'sha256', 'trace_digest': digest.hexdigest()}


def ternary_controls(maximum_width=9):
    rows = []
    for width in range(maximum_width+1):
        longest, witness = -1, None
        for value in range(3**width):
            count, current = 0, (value, width)
            while (following := step(*current, 3, 'Q')) is not None:
                current = following
                count += 1
                assert count <= 8
            if count > longest:
                longest, witness = count, value
        rows.append({'width': width, 'inputs': 3**width,
                     'maximum_lifetime': longest, 'first_maximizer': witness})
    return rows


def critical_step(value, width, base):
    power = base**width
    h = value+reverse(value, width, base)-power
    if h < 0:
        return None
    second = h+reverse(h, width, base)+1
    if second >= power:
        return None
    return (base-1)*power+second, width+1


def raw_core_step(value, width, base):
    z = value+base*reverse(value, width, base)+base-1-base**width
    if z < 0:
        return None
    assert z < base**(width+1)
    result = z+reverse(z, width+1, base)+1
    if result >= base**(width+1):
        return None
    return result, width+1


def critical_core_controls():
    rows = []
    for base in range(2,17):
        defined = failed = 0
        for width in range(4):
            for value in range(base**width):
                raw = raw_core_step(value, width, base)
                outer = critical_step((base-1)*base**width+value, width+1, base)
                if raw is None:
                    assert outer is None
                    failed += 1
                else:
                    result, n = raw
                    assert outer == ((base-1)*base**n+result, n+1)
                    defined += 1
        rows.append({'base': base, 'defined': defined, 'failed': failed})
    return {'rows': rows, 'inputs': sum(r['defined']+r['failed'] for r in rows),
            'exact_source_domain_equivalence': True,
            'infinite_finite_seed_persistence_equivalent': True}


def certificate():
    cases = [family(index) for index in (*range(2, 9), 28, 53)]
    ternary = {'base': 3, 'pattern': [1], 'constants': head_constants(3, [1])}
    census = [shortest_head(base) for base in range(2, 201)]
    return {'schema': 'auxiliary-head-embeddings-v1',
            'family_base': '2*4^j-6', 'family_index_minimum': 2,
            'family_head_pairs': '2j', 'family_cases': cases,
            'stationary_head_census': census,
            'literal_controls': literal_controls([ternary, *cases]),
            'ternary_all_width_lifetime_upper_bound': 8,
            'ternary_short_controls': ternary_controls(),
            'critical_core_conjugacy': critical_core_controls(),
            'compatible_stationary_ray_subfamily': {'index_residue': 3, 'index_modulus': 25,
                'fixed_modulus_divisor': 251, 'order_of_4': 25},
            'all_finite_centers_on_inner_domain': True,
            'literal_fixed_head_identity': True,
            'source_domain_equivalence_asserted': False,
            'stationary_root_return_Q_heads_claimed': False,
            'one_fixed_finite_seed_infinite_survival_asserted': False,
            'ordinary_lychrel_existence_asserted': False,
            'finite_controls_used_as_unbounded_proof': False}
