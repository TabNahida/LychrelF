"""Integer pulse-tail memory, including exceptional second-carry switches.

The formulas are exact on each actual path. They do not assert that an
arbitrary formal choice of switches has a legal raw realization.
"""


def column_coefficients(phase, first_low, first_high, next_high):
    if type(phase) is not int or phase < 2:
        raise ValueError('an integer relative phase at least two is required')
    if any(type(value) is not int or value not in (0, 1)
           for value in (first_low, first_high, next_high)):
        raise ValueError('reference carries must be integer bits')
    c, d, D = first_low, first_high, next_high
    return (1-3*d, 1-2*d) if phase % 2 == 0 else (d-1, c+D-1)


def lift_step(phase, c, d, D, memory, height, output_bit, switch):
    """Update rho=r+(memory+height*m)/2 along an actual raw edge."""
    K, epsilon = column_coefficients(phase, c, d, D)
    if type(memory) is not int or type(height) is not int:
        raise ValueError('memory and height must be integers')
    if memory % 2 != 1 or height % 2 != 1:
        raise ValueError('memory and height must be odd')
    if type(output_bit) is not int or output_bit not in (0, 1):
        raise ValueError('the output choice must be an integer bit')
    if type(switch) is not int or switch not in (-1, 0, 1):
        raise ValueError('the second-carry switch must be -1, zero, or one')
    return (-memory+2*epsilon+4*switch,
            2*K+2*output_bit-height+4*switch)


def memory_bounds(phase):
    column_coefficients(phase, 0, 0, 0)
    return {'without_switches': 2*phase-3,
            'all_raw_paths': 6*phase-11,
            'memory_values_in_one_mod_four_class': 3*phase-5,
            'normalized_rows': 24*(3*phase-5),
            'raw_rows': 48*(3*phase-5)}


def early_killer_interval(half, phase, c, d, reference_rho):
    """Sufficient extinction after three more columns, with past endpoints.

    The reference and initial pulse history must satisfy the frozen exact
    tail reduction. A true result is a local implication, not an assertion
    that the reference orbit ever enters this interval.
    """
    if type(half) is not int or half < 27 or half % 4 != 3:
        raise ValueError('m must be at least 27 and three modulo four')
    column_coefficients(phase, c, d, 0)
    if type(reference_rho) is not int:
        raise ValueError('the normalized reference must be an integer')
    r = reference_rho if c == 0 else 2*half-reference_rho
    return (half >= 35 and phase % 2 == 0 and c == d
            and 16*(6*phase-11) <= half
            and 32*r >= 21*half and 64*r <= 43*half)
