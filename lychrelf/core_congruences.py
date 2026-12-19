"""Necessary modular conditions for every fixed even core return.

These filters never certify a core or a Lychrel number. The proofs and
their relation to the independent outer-shell condition are recorded in
docs/core-period-congruences.md.
"""

from math import gcd


def _integer(value, name, minimum):
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} must be an integer")
    if value < minimum:
        raise ValueError(f"{name} must be at least {minimum}")


def return_progression(base, radius, width):
    """Return (residue, modulus) for all values passing both checksums.

    A None result excludes this radius at every core width. The returned
    progression describes necessary congruences, including for odd bases;
    it does not assert that any value obeys the full carry equations.
    """
    _integer(base, "base", 2)
    _integer(radius, "radius", 1)
    _integer(width, "width", 0)
    q = base - 1
    coefficient = (16**radius - 1) // 3
    reduced = q // gcd(q, coefficient)
    if reduced % 3 == 0:
        return None
    residue = pow(3, -1, reduced)
    other = base + 1
    target = (-1)**width % other
    common = gcd(reduced, other)
    if (target - residue) % common:
        return None
    multiplier = ((target - residue) // common
                  * pow(reduced // common, -1, other // common)) % (other // common)
    modulus = reduced * (other // common)
    return ((residue + reduced * multiplier) % modulus, modulus)


def candidate_values(base, radius, width):
    """Enumerate every fixed-width core that passes the two congruences."""
    progression = return_progression(base, radius, width)
    if progression is None:
        return range(0)
    residue, modulus = progression
    return range(residue, base**width, modulus)


def minimum_modular_radius(base, value):
    """Return the exact required radius divisor for a given core value.

    None means no positive radius can pass the base-minus-one checksum.
    This occurs when the remaining denominator is even. Multiplicative
    order is computed by iteration, intended for research-scale bases.
    """
    _integer(base, "base", 2)
    _integer(value, "value", 0)
    denominator = (base - 1) // gcd(base - 1, 3*value - 1)
    modulus = 3 * denominator
    if gcd(16, modulus) != 1:
        return None
    residue = 1
    for radius in range(1, modulus + 1):
        residue = 16 * residue % modulus
        if residue == 1:
            return radius
    raise AssertionError("a unit must have finite multiplicative order")


def universal_radius_divisor(base):
    """The power of three dividing base-1 must also divide every radius."""
    _integer(base, "base", 2)
    quotient, divisor = base - 1, 1
    while quotient % 3 == 0:
        quotient //= 3
        divisor *= 3
    return divisor
