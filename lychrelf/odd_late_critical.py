"""Constructive third avoiding chains in late-critical dyadic odd bases.

The local suffix is valid for every exponent k>=3. Joining it to the
stationary root word requires stationary positivity in base 3*2**k-1.
An explicit single-pair finite center closes three maps for k>=4.
No ordinary reverse-and-add existence result is asserted here.
"""
from .auxiliary_stationary_rays import positive_odd_base, root_cycle, q_step


def normalized(state):
    return state[4]+state[2]-state[3]


def raw_transition(base, source, target):
    """Recover and check the unique input for specified full carry states."""
    a, d, e, f, pending = source
    A, D, E, F, following = target
    twice = normalized(target)-a-D+base*(A+d+f)-E
    assert twice % 2 == 0
    symbol = twice//2
    u, v = symbol+a-base*A, symbol+D-base*d
    low = u+v+e-base*E
    assert following == u+v+F-base*f
    assert 0 <= symbol <= 2*base-2
    assert all(0 <= digit < base for digit in (u, v, low, pending, following))
    return symbol, low+pending


def local_suffix(exponent):
    """Critical-A model; complement all digits/carries for odd exponents."""
    if type(exponent) is not int or exponent < 3:
        raise ValueError('an integer exponent at least three is required')
    k = exponent
    base, m = 3*2**k-1, 3*2**(k-1)-1
    phases = list(range(-2, k+3))
    first = [(1, 1), (1, 0), (0, 0), (0, 0)]
    first += [(0, 1) if j % 2 == 0 else (1, 0) for j in range(2, k+2)]
    first += [(0, 0) if k % 2 == 0 else (1, 1)]
    reference_r = [(7*m+3)//4, (m-1)//2, m, 0]
    reference_r += [2*m+2-3*2**(j-2) if j % 2 == 0 else 3*2**(j-2)-2
                    for j in range(2, k+2)]
    reference_r += [1 if k % 2 == 0 else 2*m-1]
    reference = [(c, d, 1-c, 1-d, r-d+c)
                 for (c, d), r in zip(first, reference_r)]
    rho = [r-m*int(j == 0) for j, r in zip(phases, reference_r)]
    lower_first = first[:2]+[(1, 0)]*2+[(0, 0)]*k+[(0, 1)]
    lower_high = [1]*4+[int(j % 2 == 0) for j in range(2, k)]
    lower_high += [k % 2, 1-k % 2, 0]
    lower = [(a, d, 0 if n == 0 else lower_high[n-1], f,
              value-(0 if n == 0 else lower_high[n-1])+f)
             for n, ((a, d), f, value) in enumerate(zip(lower_first, lower_high, rho))]
    outer_r = [(7*m+3)//4, (3*m-1)//2, (m+1)//2, (3*m-1)//2]
    outer_r += [(m+(-1)**j*(2*j+1-3*2**(j-1)))//2 for j in range(2, k+1)]
    outer_r += ([(m+1)//2+k, (m-3)//2-k] if k % 2
                else [(m-1)//2-k, (m+1)//2+k])
    outer = [(1, 1, 0, 0, outer_r[0])]
    for value in outer_r[1:]:
        a, d = outer[-1][:2]
        outer.append((d, (value-a) % 2, 0, 0, value))
    assert len(reference) == len(lower) == len(outer) == len(phases)
    assert all(0 < value < 2*m for value in outer_r)
    if k % 2:
        def complement(row):
            return tuple(1-x for x in row[:4])+(2*m-row[4],)
        reference, lower, outer = [[complement(row) for row in rows]
                                   for rows in (reference, lower, outer)]
    middle_word, lower_word, outer_word = [], [], []
    for index in range(len(phases)-1):
        s, ss = raw_transition(base, reference[index], reference[index+1])
        assert s == ss
        x, y = raw_transition(base, lower[index], lower[index+1])
        z, xx = raw_transition(base, outer[index], outer[index+1])
        assert xx == x
        sign = 1 if k % 2 else -1
        assert y == s+sign*m*int(phases[index] in (-1, 0))
        middle_word.append(y)
        lower_word.append(x)
        outer_word.append(z)
    return {'exponent': k, 'base': base, 'phases': phases,
            'critical_class': 'D' if k % 2 else 'A',
            'reference_carries': reference, 'lower_carries': lower,
            'outer_carries': outer, 'intermediate_word': middle_word,
            'second_word': lower_word, 'third_word': outer_word,
            'terminal_phase': k+2}


def complete_chain(exponent):
    """Join the suffix to a literal stationary-prefix carry path."""
    local = local_suffix(exponent)
    base = local['base']
    if not positive_odd_base(base):
        raise ValueError('the dyadic base must be stationary-positive')
    walk = root_cycle(base)
    length, m = len(walk), base//2
    critical = length-exponent-2
    start = critical-2
    assert start >= 1
    reference = [row['state'] for row in walk]+[walk[-1]['target_state']]
    assert reference[start:] == local['reference_carries']
    lower = reference[:start]+local['lower_carries']
    outer = reference[:start]+local['outer_carries']
    stationary = [row['input_symbol'] for row in walk]
    middle = stationary[:start]+local['intermediate_word']
    bits = [(p-s)//m+1-state[1]
            for p, s, state in zip(middle, stationary, reference)]+[1]
    first = [(state[0], state[1], 1 if j == 0 else bits[j-1], bits[j],
              normalized(state)-(1 if j == 0 else bits[j-1])+bits[j])
             for j, state in enumerate(reference)]
    second, third = [], []
    for i in range(length):
        p, s = raw_transition(base, first[i], first[i+1])
        x, y = raw_transition(base, lower[i], lower[i+1])
        z, xx = raw_transition(base, outer[i], outer[i+1])
        assert p == middle[i] and s == stationary[i]
        assert y == middle[i] and xx == x
        second.append(x)
        third.append(z)
    assert all(word != stationary for word in (middle, second, third))
    sign = 1 if exponent % 2 else -1
    assert second[start]-stationary[start] == -sign*m
    assert third[start]-stationary[start] == -sign*(m-1)//2
    return {'exponent': exponent, 'base': base, 'pair_count': length,
            'critical_phase': critical, 'suffix_start': start,
            'stationary_word': stationary, 'intermediate_word': middle,
            'second_word': second, 'third_word': third,
            'first_carries': first, 'lower_carries': lower, 'outer_carries': outer,
            'all_three_source_words_nonstationary': True}


def modular_family():
    residues = sorted({sign*pow(2, j, 17) % 17 for sign in (-1, 1) for j in range(8)})
    minus_one = {str(modulus): [j for j in range(period) if pow(-2, j, modulus) == modulus-1]
                 for modulus, period in ((17, 8), (181, 180))}
    assert 5 not in residues and minus_one == {'17': [4], '181': [90]}
    assert all((3*pow(2, 10, modulus)+5) % modulus == 0 for modulus in (17, 181))
    return {'exponent_family': 'k=360*r+9, r>=0',
            'base_family': 'b=3*2**(360*r+9)-1',
            'moduli': [17, 181], 'signed_powers_two_modulo_17': residues,
            'orders_negative_two': {'17': 8, '181': 180},
            'negative_one_exponents': minus_one,
            'critical_site_count': 1, 'valuation_b_plus_5': 2,
            'third_avoiding_prefix_language_nonempty': True,
            'actual_finite_first_entry_at_time_three': True}


def finite_center(exponent):
    """One source pair and the compatible three-row central flushing."""
    if type(exponent) is not int or exponent < 4:
        raise ValueError('an integer exponent at least four is required')
    k, base = exponent, 3*2**exponent-1
    m = base//2
    local = local_suffix(k)
    stack = [local['outer_carries'][-1], local['lower_carries'][-1], (0, 0, 1, 1, 1)]
    if k % 2:
        T, P, H = (3*m+3)//2+k, m+2*k+5, 4*k+14
        assert stack == [(0, 1, 1, 1, T), (1, 0, 1, 1, 1), (0, 0, 1, 1, 1)]
        targets = [(1, 1, 1, 1, 1), (0, 0, 1, 0, P), (0, 0, 1, 1, H)]
        last = (0, 0, 1, 1, 4*k+20)
        layers = [{'pairs': [3*m+1], 'middle': None},
                  {'pairs': [T+1], 'middle': 1},
                  {'pairs': [m+2*k+7, m+2*k+10], 'middle': None},
                  {'pairs': [4*k+15, 8*k+34], 'middle': 4*k+20}]
        lower_bound = 2*k+10
    else:
        T, P, H = (m+1)//2+k, m+2*k+1, 4*k+3
        assert stack == [(0, 0, 0, 0, T), (0, 1, 1, 0, 0), (0, 0, 1, 1, 1)]
        targets = [(0, 0, 0, 0, 2*m), (1, 1, 0, 1, P), (0, 1, 1, 1, H)]
        last = (1, 1, 1, 1, 4*k-1)
        layers = [{'pairs': [m], 'middle': None},
                  {'pairs': [(5*m+1)//2+k], 'middle': 2*m},
                  {'pairs': [P, 3*m+2*k], 'middle': None},
                  {'pairs': [4*k+4, 8*k+2], 'middle': 4*k-1}]
        lower_bound = 2*k+2
    assert m >= lower_bound
    carries = [[old, new] for old, new in zip(stack, targets)]
    carries[-1].append(last)
    for row in range(3):
        source, target = layers[row], layers[row+1]
        emitted = []
        for j, symbol in enumerate(source['pairs']):
            x, y = raw_transition(base, carries[row][j], carries[row][j+1])
            assert x == symbol
            emitted.append(y)
        a, d, e, f, p = carries[row][-1]
        if source['middle'] is None:
            assert a == d and e == f and target['middle'] == p
        else:
            u = 2*source['middle']+a-base*d
            low = 2*u+e-base*f
            assert 0 <= u < base and 0 <= low < base and target['middle'] is None
            emitted.append(low+p)
        assert emitted == target['pairs']
    return {'exponent': k, 'base': base, 'terminal_stack': stack,
            'center_layers': layers, 'center_carries': carries,
            'sufficient_half_base_lower_bound': lower_bound,
            'source_center_width': 2, 'target_center_width': 5,
            'three_compatible_finite_maps': True}


def literal_finite_control(exponent):
    """Actual integer Q iterates, serialized as fixed-width digit arrays."""
    chain, center = complete_chain(exponent), finite_center(exponent)
    base, length = chain['base'], chain['pair_count']
    pairs = chain['third_word']+center['center_layers'][0]['pairs']
    low = [min(x, base-1) for x in pairs]
    digits = low+[x-y for x, y in zip(pairs, low)][::-1]
    value, width = 0, len(digits)
    for digit in reversed(digits):
        value = value*base+digit
    states, flags = [digits], []
    for step in range(4):
        current = states[-1]
        flags.append([current[j]+current[-j-1] for j in range(length)] == chain['stationary_word'])
        if step == 3:
            break
        value, width = q_step(value, width, base)
        remainder, following = value, []
        for _ in range(width):
            remainder, digit = divmod(remainder, base)
            following.append(digit)
        assert remainder == 0
        states.append(following)
    assert flags == [False, False, False, True]
    return {'exponent': exponent, 'base': base, 'pair_count': length,
            'source_width': 2*length+2, 'digit_states': states,
            'S_prefix_flags': flags, 'first_entry_time': 3}


def certificate():
    return {'schema': 'odd-late-critical-v1',
            'uniform_construction_scope': 'all k>=3 for which b=3*2**k-1 is stationary-positive',
            'family': modular_family(),
            'local_controls': [local_suffix(k) for k in range(3, 129)],
            'complete_controls': [complete_chain(k) for k in (8, 9, 10, 14)],
            'finite_center_controls': [finite_center(k) for k in range(4, 130)],
            'literal_finite_controls': [literal_finite_control(k) for k in (8, 9, 10)],
            'finite_center_scope': 'all k>=4 for which b=3*2**k-1 is stationary-positive',
            'finite_first_entry_time': 3,
            'finite_source_width': '2*L+2',
            'finite_sampling_used_as_uniform_proof': False,
            'finite_center_closure_asserted': True,
            'minimum_realizing_width_asserted': False,
            'uniform_maximum_entry_delay_asserted': False,
            'ordinary_lychrel_existence_asserted': False}
