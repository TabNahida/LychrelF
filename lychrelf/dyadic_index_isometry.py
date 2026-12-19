"""Exact index lifting for canonical dyadic fixed-suffix center numerators.

Every accepted form has (a,c)=(2,1) modulo three and d+e=0 modulo
three. Genuine center suffixes satisfy these conditions by the carry
potential theorem. This module does not decide digit feasibility or
whether a lifted 3-adic index is an ordinary nonnegative integer.
"""

from fractions import Fraction

TRANSFER = ((0, 1, 0), (0, 0, 1), (64, 12, -3))


def _form(form):
    if len(form) != 4 or any(type(x) is not int for x in form):
        raise ValueError("four integer canonical center coefficients are required")
    a, c, d, e = form
    if (a % 3, c % 3) != (2, 1) or (d+e) % 3:
        raise ValueError("the canonical row and offset congruences must hold")
    return a, c, d, e


def _integer(value, name, minimum=None):
    if type(value) is not int or (minimum is not None and value < minimum):
        raise ValueError(f"{name} must be an integer" + (f" at least {minimum}" if minimum is not None else ""))


def _unit(value):
    unit = Fraction(value)
    if unit.numerator % 3 == 0 or unit.denominator % 3 == 0:
        raise ValueError("the numerator rescaling must be a rational 3-adic unit")
    return unit


def initial_pairs(form):
    """Return the three canonical (C,D) pairs determining every integer index."""
    a, c, d, e = _form(form)
    return ((a+10*c+16*d, -2*a-4*c+16*e),
            (9*a+26*c+64*d, -18*a-52*c+64*e),
            (49*a+170*c+256*d, 30*a-84*c+256*e))


def _multiply(left, right, modulus=None):
    result = tuple(tuple(sum(x*y for x, y in zip(row, column))
                         for column in zip(*right)) for row in left)
    return result if modulus is None else tuple(tuple(x % modulus for x in row) for row in result)


def _power(index, modulus=None):
    _integer(index, "index")
    if index >= 0:
        factor = TRANSFER
    else:
        inverse64 = Fraction(1, 64) if modulus is None else pow(64, -1, modulus)
        factor = ((-12*inverse64, 3*inverse64, inverse64), (1, 0, 0), (0, 1, 0))
    result = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    count = abs(index)
    while count:
        if count & 1:
            result = _multiply(result, factor, modulus)
        count //= 2
        if count:
            factor = _multiply(factor, factor, modulus)
    return result


def pair_at(form, index, *, unit=1):
    """Return exact rational numerator values at any integer index.

    Positive indices can create very large integers. Use numerator_residue
    when only a congruence is needed. Negative canonical indices lie in
    Z[1/2]; optional rational unit rescaling remains integral at three.
    """
    pairs, multiplier = initial_pairs(form), _unit(unit)
    row = _power(index)[0]
    return tuple(multiplier*sum(row[i]*pairs[i][j] for i in range(3)) for j in range(2))


def numerator_residue(form, index, precision, *, unit=1):
    """Return unit*C_index modulo 3**precision without constructing C_index."""
    _integer(precision, "precision", 1)
    pairs, multiplier = initial_pairs(form), _unit(unit)
    modulus = 3**precision
    row = _power(index, modulus)[0]
    value = sum(row[i]*pairs[i][0] for i in range(3)) % modulus
    scale = multiplier.numerator*pow(multiplier.denominator, -1, modulus) % modulus
    return value*scale % modulus


def lift_target_index(form, target, precision, *, unit=1):
    """Return the unique compatible index modulo each 3-power up to precision.

    An empty tail of base-three digits is not inferred from finite output.
    A nonnegative solution, if one exists, lies in every returned class.
    """
    _, _, d, _ = _form(form)
    _integer(target, "target")
    _integer(precision, "precision", 1)
    multiplier = _unit(unit)
    scale3 = multiplier.numerator*pow(multiplier.denominator, -1, 3) % 3
    inverse_scale3 = pow(scale3, -1, 3)
    index = (d-target*inverse_scale3) % 3
    rows = [{"precision": 1, "modulus": 3, "index_residue": index,
             "base_three_digit": index}]
    for r in range(1, precision):
        modulus = 3**r
        value = numerator_residue(form, index, r+1, unit=multiplier)
        difference = (target-value) % (3*modulus)
        assert difference % modulus == 0
        digit = (difference//modulus)*inverse_scale3 % 3
        index += digit*modulus
        assert numerator_residue(form, index, r+1, unit=multiplier) == target % (3*modulus)
        rows.append({"precision": r+1, "modulus": 3*modulus,
                     "index_residue": index, "base_three_digit": digit})
    assert numerator_residue(form, index, precision, unit=multiplier) == target % (3**precision)
    return {"target": target, "unit": str(multiplier), "rows": rows}
