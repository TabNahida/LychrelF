"""Exact rational roots of unshifted odd Lucas multiplication polynomials.

The finite denominator bound is a theorem, not a search cutoff. These
roots classify a particular factorization route, not all factorizations.
"""

from fractions import Fraction
from math import gcd, isqrt


def multiplier_coefficients(multiplier):
    """Return coefficients of U_(ell*m) / 2^(ell*m) in z=U_m/2^m."""
    if type(multiplier) is not int or multiplier < 1 or multiplier % 2 == 0:
        raise ValueError("a positive odd multiplier is required")
    previous, current = [0, 1], [0, 3, 0, -15]
    if multiplier == 1:
        return previous
    for _ in range(3, multiplier, 2):
        following = [0]*(len(current)+2)
        for j, coefficient in enumerate(current):
            following[j] += 2*coefficient
            following[j+2] -= 15*coefficient
        for j, coefficient in enumerate(previous):
            following[j] -= coefficient
        previous, current = current, following
    return current


def multiplier_value(multiplier, value):
    """Evaluate with exact rational arithmetic."""
    answer = Fraction(0)
    for coefficient in reversed(multiplier_coefficients(multiplier)):
        answer = answer*value+coefficient
    return answer


def rational_multiplier_roots(length, parity):
    """Every nonzero rational root for every odd multiplier ell>=3.

    The output includes roots in both split and nonsplit columns. The
    central root zero, present for every odd multiplier, is omitted.
    """
    if type(length) is not int or length < 2 or parity not in ("odd", "even"):
        raise ValueError("canonical parity and suffix length at least two required")
    budget = 2*length-(2 if parity == "odd" else 3)
    L, rows = 4**length, []
    phase = 2*length+(4 if parity == "odd" else 3)
    for multiplier in range(3, budget+1, 2):
        for exponent in range(1, budget//multiplier+1):
            denominator = 2**exponent
            bound = isqrt(4*denominator*denominator//15)
            for numerator in range(-bound, bound+1):
                if not numerator or gcd(numerator, denominator) != 1:
                    continue
                q = Fraction(numerator, denominator)
                value = multiplier_value(multiplier, q)
                r = L*value/(4 if parity == "odd" else -8)
                if r.denominator != 1:
                    raise AssertionError("the proved denominator bound must give integral r")
                r = int(r)
                discriminant = L*L-(60 if parity == "odd" else 240)*r*r
                if discriminant < 0:
                    continue
                h = isqrt(discriminant)
                rows.append({"parity": parity, "length": length, "multiplier": multiplier,
                             "root_numerator": numerator, "root_denominator_exponent": exponent,
                             "r": r, "discriminant": discriminant,
                             "split": h*h == discriminant,
                             "index_residue": -phase*pow(2, -1, multiplier) % multiplier,
                             "index_modulus": multiplier})
    return rows
