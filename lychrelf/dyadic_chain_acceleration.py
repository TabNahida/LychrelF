"""Exact stopping times and logarithmic-multiplication jumps on one carry chain.

The boundary prefix and repeated 00001100 loop are fixed. These functions
do not classify other carry choices or construct a returning core.
"""

from fractions import Fraction


def require_base(base):
    if type(base) is not int or base < 2:
        raise ValueError("an integer base at least two is required")


def require_count(count):
    if type(count) is not int or count < 0:
        raise ValueError("a nonnegative integer repetition count is required")


def max_loop_repetitions(base):
    """Return the exact legal count, or None when the boundary is unavailable."""
    require_base(base)
    if base % 16 != 2:
        return None
    value = 8*base*base+29*base+38
    valuation = (value & -value).bit_length()-1
    return (valuation-4)//2


def matrix_product(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def matrix_power(count):
    require_count(count)
    answer, factor = (1, 0, 0, 1), (-3, -2, 2, -4)
    while count:
        if count & 1:
            answer = matrix_product(answer, factor)
        count //= 2
        if count:
            factor = matrix_product(factor, factor)
    return answer


def hierarchy_coefficients(count):
    """Return P,Q,R,S,d for p=(P*b+Q)/d, t=(R*b+S)/(d/2)."""
    require_count(count)
    a, b, c, d = matrix_power(count)
    scale = 1 << (2*count)
    numerators = (32*scale-17*a+22*b, -32*scale+2*a+68*b,
                  128*scale-17*c+22*d, -128*scale+2*c+68*d)
    divisors = (15, 15, 30, 30)
    coefficients = []
    for numerator, divisor in zip(numerators, divisors):
        coefficient, remainder = divmod(numerator, divisor)
        assert remainder == 0
        coefficients.append(coefficient)
    assert coefficients[0] % 2 == 1
    return (*coefficients, 16*scale)


def base_residue(count):
    """Unique legal base residue modulo 2**(2*count+4), without Hensel iteration."""
    p, q, _, _, denominator = hierarchy_coefficients(count)
    return -q*pow(p, -1, denominator) % denominator, denominator


def rational_state(base, count):
    """Formal affine state, including deliberately illegal comparison states."""
    require_base(base)
    p, q, r, s, denominator = hierarchy_coefficients(count)
    return Fraction(p*base+q, denominator), Fraction(r*base+s, denominator//2)


def chain_state(base, count):
    """Jump to a legal chain state using O(log(count+1)) matrix products."""
    require_count(count)
    maximum = max_loop_repetitions(base)
    if maximum is None or count > maximum:
        raise ValueError("the fixed boundary and requested loop prefix are not legal")
    p, t = rational_state(base, count)
    assert p.denominator == t.denominator == 1
    assert 0 <= p < base and 0 <= t < base
    return int(p), int(t)


def terminal_state(base):
    """Exact last legal state and first failed loop integrality witness."""
    maximum = max_loop_repetitions(base)
    if maximum is None:
        return None
    p, t = chain_state(base, maximum)
    next_low_numerator = -3*p-2*t+2*(base-1)
    assert next_low_numerator % 4 != 0
    return {"base": base, "maximum_loop_repetitions": maximum,
            "last_state": [p, t],
            "first_failed_low_numerator_mod_four": next_low_numerator % 4}


def exit_edges(base, count):
    """Every legal next carry edge at one accelerated hierarchy state."""
    p, t = chain_state(base, count)
    e = 1-p % 2
    f_low = base-1-t+(p+1)//2
    g = f_low % 2
    low_without_h = f_low//2-p
    assert 0 <= f_low < base and 0 <= low_without_h < base
    result = []
    for f in range(1+(f_low < base-1)):
        for h in range(1+(low_without_h > 0)):
            result.append({"carries": [0, g, 0, f, 1, e, 0, h],
                           "state": [low_without_h-h, f_low+f]})
    return result
