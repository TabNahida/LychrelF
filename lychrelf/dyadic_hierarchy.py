"""Exact domains for repeated 00001100 carry prefixes across integer bases."""

from fractions import Fraction as F


def hensel_residue(exponent):
    """Unique root of 8*b*b+29*b+38 modulo 2**exponent."""
    if type(exponent) is not int or exponent < 0:
        raise ValueError('a nonnegative integer exponent is required')
    residue, modulus = 0, 1
    for _ in range(exponent):
        if (8*residue*residue+29*residue+38) % (2*modulus):
            residue += modulus
        modulus *= 2
    return residue


def ceil_fraction(value):
    return -((-value.numerator)//value.denominator)


def digit_lower_bound(slope, constant):
    """Both digit inequalities are lower bounds when 0 < slope < 1."""
    assert 0 < slope < 1
    return max(ceil_fraction(-constant/slope), ceil_fraction((constant+1)/(1-slope)))


def profiles(maximum_repetitions):
    if type(maximum_repetitions) is not int or maximum_repetitions < 0:
        raise ValueError('a nonnegative integer repetition count is required')
    p, q, r, s, denominator = 1, -2, 5, -2, 16
    lower, lucas, following_lucas = 2, 1, -3
    records = []
    for n in range(maximum_repetitions+1):
        assert p == lucas*lucas and p % 2
        residue = -q*pow(p, -1, denominator) % denominator
        assert residue == hensel_residue(2*n+4)
        minimum = lower+(residue-lower) % denominator
        records.append({'repetitions': n, 'p': [p, q, denominator],
            't': [r, s, denominator//2], 'square_root_of_p_numerator': lucas,
            'domain': {'residue': residue, 'modulus': denominator,
                       'minimum_base': minimum, 'maximum_base': None},
            'unrounded_digit_lower_bound': lower})
        if n == maximum_repetitions:
            break
        pp, qq = -3*p-4*r+2*denominator, -3*q-4*s-2*denominator
        rr, ss = p-4*r+2*denominator, q-4*s-2*denominator
        old_p = F(p, denominator), F(q, denominator)
        new_p = F(pp, 4*denominator), F(qq, 4*denominator)
        new_t = F(rr, 2*denominator), F(ss, 2*denominator)
        radial_sum = tuple(a+b for a, b in zip(old_p, new_p))
        half_p = tuple(x/2 for x in old_p)
        lower = max(lower, *(digit_lower_bound(*digit)
                             for digit in (old_p, new_p, new_t, radial_sum, half_p)))
        p, q, r, s, denominator = pp, qq, rr, ss, 4*denominator
        lucas, following_lucas = following_lucas, following_lucas-4*lucas
    return records
