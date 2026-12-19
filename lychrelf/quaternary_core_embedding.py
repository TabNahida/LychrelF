"""Exact base-four core embeddings and complete necessary flank graphs.

Retained widths include leading zeros and the empty word. The graph permits
both inward carry bits; it does not assert that every path has a center.
The persistence equivalence is a reduction, not an existence theorem.
"""


def check_word(value, width):
    if type(width) is not int or width < 0:
        raise ValueError("a nonnegative integer retained width is required")
    if type(value) is not int or not 0 <= value < 4**width:
        raise ValueError("the integer value must fit its retained base-four width")


def reverse(value, width):
    check_word(value, width)
    result = 0
    for _ in range(width):
        value, digit = divmod(value, 4)
        result = 4*result+digit
    return result


def plateau_step(value, width):
    """Return P(value,width), or None when the compressed plateau exits."""
    h = value+reverse(value, width)+1
    return None if h >= 4**width else (h+reverse(h, width), width+1)


def core_step(value, width):
    """Return (raw F output, failure kind); never remove E padding."""
    z = value+4*reverse(value, width)+3-4**width
    if not 0 <= z < 4**(width+1):
        return None, 'central'
    output = z+reverse(z, width+1)+1
    if output >= 4**(width+1):
        return None, 'image'
    return (output, width+1), None


def short_embedding(value, width):
    """Q0(X) = 113 X 01, adding five digits."""
    check_word(value, width)
    return 23*4**(width+2)+16*value+1, width+5


def long_embedding(value, width):
    """Q(X) = 1133 X 001 = Q0(E(X)), adding seven digits."""
    check_word(value, width)
    return 95*4**(width+3)+64*value+1, width+7


def stationary_wrapper(value, width):
    """C(X) = 113 X 101; its first P map always exists."""
    check_word(value, width)
    return 23*4**(width+3)+64*value+17, width+6


def exit_wrapper(value, width):
    """D(X) = 113 X 201."""
    check_word(value, width)
    return 23*4**(width+3)+64*value+33, width+6


def stationary_exit(value, width):
    """Compute P(C(X)) via D only when the inner P(X) is undefined."""
    h = value+reverse(value, width)+1
    if h < 4**width:
        raise ValueError("the inner center must already exit the plateau")
    j = h-4**width
    return exit_wrapper(4**width+j+reverse(j, width), width+1)


def flank_transitions(left, right, flank_width):
    """Every necessary outer transition, labeled by its two center carries."""
    check_word(left, flank_width)
    check_word(right, flank_width)
    if flank_width < 1:
        raise ValueError("the flank width must be positive")
    block = 4**flank_width
    alpha, low = divmod(right+reverse(left, flank_width)+1, block)
    for delta in (0, 1):
        high = left+reverse(right, flank_width)+delta
        if high >= block:
            continue
        beta, final_low = divmod(low+reverse(high, flank_width), block)
        for epsilon in (0, 1):
            final_left, offset = divmod(high+reverse(low, flank_width)+epsilon, 4)
            yield (final_left, final_low), {
                'alpha': alpha, 'delta': delta, 'beta': beta,
                'epsilon': epsilon, 'offset': offset,
            }


def flank_graph(flank_width, start, critical):
    """Complete BFS closure, with a rank after deleting all self-loops."""
    states, index, edges = [start], {start: 0}, []
    for source, state in enumerate(states):
        for target, labels in flank_transitions(*state, flank_width):
            if target not in index:
                index[target] = len(states)
                states.append(target)
            edges.append((source, index[target], labels))
    outgoing = [set() for _ in states]
    for source, target, _ in edges:
        if source != target:
            outgoing[source].add(target)
    ranks, active = {}, set()

    def rank(source):
        if source in ranks:
            return ranks[source]
        if source in active:
            raise ValueError("a cycle remains after removing the critical self-loop")
        active.add(source)
        ranks[source] = max((rank(target)+1 for target in outgoing[source]), default=0)
        active.remove(source)
        return ranks[source]

    return {'flank_width': flank_width, 'states': states, 'starts': [0], 'edges': edges,
            'critical_index': index[critical], 'off_loop_ranks': [rank(i) for i in range(len(states))],
            'self_loop_indices': [i for i, (a, b, _) in enumerate(edges) if a == b],
            'complete': True, 'arbitrary_center_branch_choices_are_relaxed': True}


def orbit_control(value, width, embedding, cap=256):
    """A bounded diagnostic; raise if it cannot certify finite termination."""
    state, steps = (value, width), 0
    embedded = embedding(*state)
    while True:
        following, failure = core_step(*state)
        if following is None:
            break
        assert plateau_step(*embedded) == embedding(*following)
        embedded, state, steps = embedding(*following), following, steps+1
        if steps >= cap:
            raise RuntimeError("the diagnostic core orbit cap was reached")
    residual = 0
    while (following := plateau_step(*embedded)) is not None:
        embedded, residual = following, residual+1
        if residual > 5:
            raise AssertionError("the embedded failure exceeded the proved residual bound")
    assert 1 <= residual <= 5
    if failure == 'central':
        assert residual == 2
    return steps, failure, residual


def orbit_controls(maximum_width=6):
    rows = {}
    for name, embedding in (('short', short_embedding), ('long', long_embedding)):
        count, maximum, histogram, initial, witnesses = 0, 0, {}, {}, {}
        for width in range(maximum_width+1):
            for value in range(4**width):
                steps, failure, residual = orbit_control(value, width, embedding)
                count, maximum = count+1, max(maximum, steps)
                key = f'{failure}:{residual}'
                histogram[key] = histogram.get(key, 0)+1
                if steps == 0:
                    initial[key] = initial.get(key, 0)+1
                witnesses.setdefault(key, {'value': value, 'width': width,
                                           'core_lifetime': steps,
                                           'embedded_lifetime': steps+residual})
        rows[name] = {'inputs': count, 'maximum_core_lifetime': maximum,
                      'residual_histogram': histogram, 'initial_failure_histogram': initial,
                      'witnesses': witnesses}
    return {'maximum_input_width': maximum_width, 'diagnostic_cap': 256,
            'complete_within_input_range': True, 'embeddings': rows}


def build_certificate():
    return {
        'schema': 'quaternary-core-embedding-v1', 'base': 4,
        'retained_leading_zeros': True, 'empty_word_included': True,
        'short_graph': flank_graph(2, (5, 1), (5, 1)),
        'long_graph': flank_graph(3, (23, 33), (23, 1)),
        'wrappers': {'short': '113 X 01', 'long': '1133 X 001',
                     'stationary': '113 X 101', 'exit': '113 X 201'},
        'core_definition': {'intermediate': 'x + 4*R_n(x) + 3 - 4^n',
                            'output': 'z + R_(n+1)(z) + 1',
                            'output_width_increment': 1,
                            'domain': '0 <= z < 4^(n+1) and output < 4^(n+1)',
                            'normalization_performed': False},
        'lifetime_bounds': {'successful_core_maps': 'T', 'minimum_additional_plateau_maps': 1,
                            'maximum_additional_plateau_maps': 5,
                            'central_failure_additional_maps': 2,
                            'initial_failure_T_zero_included': True},
        'indefinite_survival_equivalence': {
            'embedded_source_and_raw_core': True,
            'existence_of_finite_seed_plateau_and_raw_core': True,
            'normalized_core_via_frozen_E_padding': True},
        'ordinary_lychrel_existence_asserted': False,
        'one_fixed_finite_seed_infinite_survival_asserted': False,
        'universal_plateau_termination_asserted': False,
        'uniform_C_wrapper_overhead_asserted': False,
        'image_failure_residual_exactly_four_or_five_asserted': False,
        'orbit_controls': orbit_controls(),
    }
