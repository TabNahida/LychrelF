"""Local signed-root pulse windows, with explicit scope restrictions.

The odd-phase witnesses are legal local raw paths on qualifying reference
cycles. They are not asserted reachable from the critical pulse seed.
"""

BACKWARD_COORDINATES = (13, 4, 19, 1, 10, 16)
BACKWARD_CLASSES = ((0, 0), (1, 0), (0, 1), (1, 0), (1, 1), (0, 1))
BACKWARD_HEIGHTS = (1, 1, -1, 3, -1, -1)
BACKWARD_MEMORIES = (-1, 3, -5, 7, -7, 5)
BACKWARD_OUTPUT_BITS = (1, 0, 0, 0, 1, 1)


def _half(half):
    if type(half) is not int or half < 27 or half % 4 != 3:
        raise ValueError('m must be at least 27 and three modulo four')


def _length(length):
    if type(length) is not int or length < 1:
        raise ValueError('a positive integer window length is required')


def decode_reference(half, coordinate):
    """Decode one ordinary stationary coordinate, including its first carries."""
    _half(half)
    modulus = 4*half+9
    if type(coordinate) is not int or not 0 <= coordinate < modulus:
        raise ValueError('the coordinate must be its canonical modular residue')
    w = coordinate
    if 1 <= w <= half+1:
        return 1, 0, w-2
    if half+3 <= w <= 2*half+3:
        return 1, 1, w-3
    if 2*half+6 <= w <= 3*half+6:
        return 0, 0, w-2*half-6
    if 3*half+8 <= w <= 4*half+8:
        return 0, 1, w-2*half-7
    raise ValueError('the coordinate is outside the four ordinary classes')


def root_reference(half, offset):
    _half(half)
    if type(offset) is not int:
        raise ValueError('the offset must be an integer')
    modulus = 4*half+9
    w = 5*pow(2, -1, modulus)*pow(-2, offset, modulus) % modulus
    return decode_reference(half, w)


def constant(half, offset, root_parity):
    if root_parity not in (0, 1):
        raise ValueError('root parity must be zero or one')
    c, d, r = root_reference(half, offset)
    _, following_high, _ = root_reference(half, offset+1)
    if (offset+root_parity) % 2 == 0:
        return 3*half+1-half*d-r-c-following_high
    return half-1-r+(3*half+2)*d


def even_root_survivor_values(half, complemented=False):
    """Necessary root-layer values for a raw path through both columns.

    The outer row may have arbitrary legal boundary history. The returned
    set is a necessary overapproximation, not a raw existence assertion.
    """
    _half(half)
    values = {half-2, half-1, half, half+1, 2*half+1}
    return {2*half-value for value in values} if complemented else values


def early_even_root_kills(half, relative_phase, switched_history=True):
    """Sufficient memory-bound criterion at an even signed-root visit."""
    _half(half)
    if type(relative_phase) is not int or relative_phase < 4 or relative_phase % 2:
        raise ValueError('the relative root phase must be even and at least four')
    bound = 6*relative_phase-11 if switched_history else 2*relative_phase-3
    return bound < half-6


def local_window_half_bound(radius):
    _length(radius)
    return 20*2**radius+64*radius+256


def odd_backward_path(half, depth):
    """An explicit backward path ending at root memory -1 and height one.

    Rows are returned in increasing backward depth j, i.e. offsets -j.
    At j>=1 output_bit chooses the edge from -j to -j+1.
    """
    _half(half)
    _length(depth)
    if (half-3) % 2**depth or half < 64*depth+256:
        raise ValueError('the dyadic congruence and backward margin are required')
    modulus = 4*half+9
    rows = []
    for j in range(depth+1):
        residue = j % 6
        sign = (-1)**j
        denominator = 2**(j+1)
        numerator = BACKWARD_COORDINATES[residue]*denominator-5*sign
        assert numerator % 21 == 0
        multiplier = numerator//21
        numerator = multiplier*modulus+5*sign
        assert numerator % denominator == 0
        w = numerator//denominator
        c, d, r = decode_reference(half, w)
        assert (c, d) == BACKWARD_CLASSES[residue]
        s = BACKWARD_MEMORIES[residue]-4*(j//6)*sign
        h = BACKWARD_HEIGHTS[residue]
        numerator = 2*r+s+h*half
        assert numerator % 2 == 0
        rho = numerator//2
        assert 1 <= rho < 2*half and 1 <= r < 2*half
        rows.append({'offset': -j, 'coordinate': w, 'reference': (c, d, r),
                     'memory': s, 'height': h, 'rho': rho,
                     'output_bit': BACKWARD_OUTPUT_BITS[residue] if j else None})
    return rows


def odd_forward_path(half, length):
    """A selected local path from the lower root value (m+1)/2."""
    _half(half)
    _length(length)
    if half < local_window_half_bound(length):
        raise ValueError('the forward exponential margin is required')
    rows = []
    for offset in range(length+1):
        if offset == 0:
            rho, memory, height = (half+1)//2, -1, 1
        else:
            x = 5*2**(offset-1)
            if offset % 2:
                rho = (half-1)//2-x+offset+2
                memory, height = 2*offset-1, -3
            else:
                rho = (half+1)//2+x-offset-2
                memory, height = 1-2*offset, 1
        c, d, r = root_reference(half, offset)
        assert 2*rho == 2*r+memory+height*half
        assert 1 <= rho < 2*half and 1 <= r < 2*half
        rows.append({'offset': offset, 'reference': (c, d, r),
                     'memory': memory, 'height': height, 'rho': rho,
                     'output_bit': offset % 2})
    return rows


def odd_local_path(half, radius, complemented=False):
    """Join both selected paths; no critical-seed reachability is asserted."""
    _half(half)
    _length(radius)
    if half < local_window_half_bound(radius):
        raise ValueError('the two-sided window margin is required')
    rows = list(reversed(odd_backward_path(half, radius)[1:]))
    rows += odd_forward_path(half, radius)
    if complemented:
        rows = [dict(row, reference=(1-row['reference'][0], 1-row['reference'][1],
                                    2*half-row['reference'][2]),
                     memory=-row['memory'], height=-row['height'],
                     rho=2*half-row['rho'], output_bit=1-row['output_bit'],
                     **({'coordinate': 4*half+9-row['coordinate']}
                        if 'coordinate' in row else {}))
                for row in rows]
    return rows


def qualifying_dyadic_exponents(radius):
    """Exponent class for 6661^k = 21 modulo 2^(radius+2).

    This computes only small modular powers, never the enormous base itself.
    The all-exponent primality, order, positivity and lifting proofs are in
    docs/odd-pulse-root-window.md.
    """
    _length(radius)
    if radius < 2:
        raise ValueError('radius at least two fixes valuation two as well')
    exponent = 0
    for bits in range(3, radius+3):
        old_period = 2**(bits-3)
        candidates = [candidate for candidate in (exponent, exponent+old_period)
                      if pow(6661, candidate, 2**bits) == 21 % 2**bits]
        assert len(candidates) == 1
        exponent = candidates[0]
    return exponent, 2**radius
