"""Exact base-four Q two-map growth language and persistent defect seeds.

Q retains leading zeros. Radial words contain outside-in opposite-digit
sums and, at odd width, one central digit. This module concerns Q only.
"""
from collections import Counter
from functools import lru_cache
from itertools import product


def reverse(value, width):
    if type(width) is not int or width < 0 or type(value) is not int or not 0 <= value < 4**width:
        raise ValueError("value must fit a nonnegative retained width")
    result = 0
    for _ in range(width):
        value, digit = divmod(value, 4)
        result = 4*result+digit
    return result


def q_step(value, width):
    first = value+reverse(value, width)
    return None if first >= 4**width else (first+reverse(first, width)+1, width+1)


def radial(value, width):
    reverse(value, width)  # Validate even an empty word.
    digits = [(value//4**i) % 4 for i in range(width)]
    return tuple(digits[i]+digits[-1-i] for i in range(width//2)), (digits[width//2] if width % 2 else None)


def realize(pairs, center=None):
    pairs = tuple(pairs)
    if any(type(s) is not int or not 0 <= s <= 6 for s in pairs):
        raise ValueError("radial pair sums must be integers from zero through six")
    if center is not None and (type(center) is not int or not 0 <= center < 4):
        raise ValueError("a central digit must be from zero through three")
    width = 2*len(pairs)+(center is not None)
    value = sum(min(s, 3)*4**i+max(s-3, 0)*4**(width-1-i) for i, s in enumerate(pairs))
    if center is not None:
        value += center*4**len(pairs)
    return value, width


def decode(code, width):
    if type(width) is not int or width < 0 or type(code) is not int or not 0 <= code < 7**(width//2)*4**(width % 2):
        raise ValueError("radial code must fit its retained width")
    pairs = []
    for _ in range(width//2):
        code, symbol = divmod(code, 7)
        pairs.append(symbol)
    return tuple(pairs), code if width % 2 else None


@lru_cache(None)
def row_edges(state, symbol):
    """All legal paired columns: (output radial sum, inward carry state)."""
    c, d, e, f, pending = state
    cc, low_first = divmod(symbol+c, 4)
    result = []
    for dd, ff in product((0, 1), repeat=2):
        high_first = symbol+dd-4*d
        if not 0 <= high_first < 4:
            continue
        ee, low_second = divmod(low_first+high_first+e, 4)
        high_second = low_first+high_first+ff-4*f
        if 0 <= high_second < 4:
            result.append((low_second+pending, (cc, dd, ee, ff, high_second)))
    return tuple(result)


def close(state, center):
    """Close the middle exactly; return an output digit or pair sum."""
    c, d, e, f, pending = state
    if center is None:
        return pending if c == d and e == f else None
    dd, first = divmod(2*center+c, 4)
    ff, second = divmod(2*first+e, 4)
    return second+pending if dd == d and ff == f else None


ROOTS = tuple((0, 0, 1, carry, carry) for carry in (0, 1))
START = frozenset((first, second, 2) for first, second in product(ROOTS, repeat=2))


@lru_cache(None)
def growth_edges(state, symbol):
    first, second, pending = state
    return frozenset((aa, bb, symbol) for middle, aa in row_edges(first, symbol)
                     for output, bb in row_edges(second, middle) if output == pending)


@lru_cache(None)
def accepts_center(state, center):
    first, second, pending = state
    middle = close(first, center)
    if middle is None:
        return False
    if center is None:
        return close(second, middle) == pending
    return any(output == pending and close(target, None) == center
               for output, target in row_edges(second, middle))


@lru_cache(None)
def growth_dfa():
    states, index, rows = [START], {START: 0}, []
    for state in states:
        row = []
        for symbol in range(7):
            following = frozenset(target for item in state for target in growth_edges(item, symbol))
            if following not in index:
                index[following] = len(states)
                states.append(following)
            row.append(index[following])
        rows.append(tuple(row))
    even = tuple(any(accepts_center(q, None) for q in state) for state in states)
    odd = tuple(tuple(d for d in range(4) if any(accepts_center(q, d) for q in state)) for state in states)
    return tuple(states), tuple(rows), even, odd


def accepts(pairs, center=None):
    pairs = tuple(pairs)
    realize(pairs, center)  # Check alphabet and central digit.
    _, rows, even, odd = growth_dfa()
    state = 0
    for symbol in pairs:
        state = rows[state][symbol]
    return even[state] if center is None else center in odd[state]


def counts(maximum_width):
    _, rows, even, odd = growth_dfa()
    population, result = Counter({0: 1}), []
    for radius in range(maximum_width//2+1):
        result.append({'width': 2*radius, 'radial_growth_seeds': sum(n*even[i] for i, n in population.items())})
        if 2*radius+1 <= maximum_width:
            result.append({'width': 2*radius+1, 'radial_growth_seeds': sum(n*len(odd[i]) for i, n in population.items())})
        following = Counter()
        for state, number in population.items():
            for target in rows[state]:
                following[target] += number
        population = following
    return result


def accepted_codes(width):
    """Enumerate radial codes; intended for the bounded validation controls."""
    return [code for code in range(7**(width//2)*4**(width % 2)) if accepts(*decode(code, width))]


def defect_seed(center_width):
    if type(center_width) is not int or center_width < 0:
        raise ValueError("center width must be a nonnegative integer")
    ones = (4**center_width-1)//3
    return 4*4**(center_width+3)+64*ones+13, center_width+6


def word(value, width):
    reverse(value, width)
    return ''.join(str((value//4**i) % 4) for i in reversed(range(width)))


def build_certificate():
    states, rows, even, odd = growth_dfa()
    examples = []
    for m in range(5):
        state, orbit = defect_seed(m), []
        for time in range(9):
            orbit.append({'time': time, 'value': state[0], 'width': state[1], 'word': word(*state)})
            state = q_step(*state)
            assert state is not None
        examples.append({'ones_center_width': m, 'orbit': orbit})
    return {
        'schema': 'quaternary-auxiliary-defects-v1', 'base': 4, 'map': 'Q',
        'retained_leading_zeros': True, 'empty_source_included': True,
        'growth_equation': 'radial(Q^2(C)) = (2) radial(C)',
        'all_width_growth_language_proved': True,
        'infinite_nonpalindromic_Q_finite_seeds_proved': True,
        'ordinary_lychrel_existence_asserted': False,
        'all_infinite_Q_orbits_classified': False,
        'periodic_finite_head_P_obstruction_evaded': False,
        'dfa': {'states': [sorted(s) for s in states], 'transitions': rows,
                'even_acceptance': even, 'odd_accepting_digits': odd,
                'state_count': len(states), 'nfa_state_count': len(set().union(*states))},
        'counts': counts(40),
        'bounded_accepted_codes': [{'width': n, 'codes': accepted_codes(n)} for n in range(13)],
        'defect_pattern': [1, 4, 0], 'stationary_padding': [2],
        'defect_examples': examples,
        'smaller_predecessor': {'value': 52, 'width': 5, 'word': '00310', 'Q_value': 269, 'Q_width': 6},
    }
