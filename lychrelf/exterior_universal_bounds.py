"""Sharp mean-growth bounds for endpoint cycles in every integer base.

The explicit scalar potentials are proved in universal-exterior-growth.md.
Endpoint feasibility alone does not prove a full reverse-and-add family.
"""

from fractions import Fraction


def _base(base):
    if isinstance(base, bool) or not isinstance(base, int) or base < 2:
        raise ValueError("base must be an integer at least two")


def scalar_endpoint_step(base, digit_sum, carry):
    """Return (next endpoint-digit sum, overflow) for a possible step."""
    _base(base)
    if (isinstance(digit_sum, bool) or not isinstance(digit_sum, int)
            or not 1 <= digit_sum <= 2*base-2):
        raise ValueError("endpoint sum must lie between one and 2*base-2")
    if isinstance(carry, bool) or not isinstance(carry, int) or carry not in (0, 1):
        raise ValueError("carry must be the integer zero or one")
    overflow = (digit_sum+carry)//base
    return ((digit_sum % base)+1 if overflow else 2*digit_sum+carry), overflow


def endpoint_potentials(base, digit_sum):
    """Explicit potentials for L*g-p>=0 and n*p-d*g>=0."""
    scalar_endpoint_step(base, digit_sum, 0)
    lower = -(digit_sum.bit_length()-1)
    if base == 2:
        upper = 0
    elif base == 3:
        upper = (0, -3, -1, -2, 0)[digit_sum]
    elif base == 4:
        upper = (0, -3, -1, -1, -2, 0, 0)[digit_sum]
    elif digit_sum < base:
        upper = digit_sum.bit_length()-1
    else:
        upper = (digit_sum-base+1).bit_length()
    return lower, upper


def universal_endpoint_bounds(base):
    """Return sharp necessary bounds, and explicit endpoint witnesses."""
    _base(base)
    length = base.bit_length()
    upper = Fraction(1) if base == 2 else Fraction(2, 3) if base <= 4 else Fraction(1, 2)
    # Reading the remaining binary digits of b sends endpoint sum 1 to b.
    lower_carries = [int(bit) for bit in bin(base)[3:]]+[0]
    upper_carries = ([1, 0] if base == 2 else [0, 1, 0] if base == 3
                     else [1, 1, 0] if base == 4 else [0, 0])

    def witness(start, carries):
        states, overflows = [start], []
        for carry in carries:
            low, high = states[-1]
            total = low+high
            overflow = (total+carry)//base
            states.append((total % base, 1 if overflow else total+carry))
            overflows.append(overflow)
        assert states[-1] == start
        return {"states": states, "high_carries": carries, "overflows": overflows,
                "period": len(carries), "growth": sum(overflows)}

    return {
        "base": base, "minimum_growth_rate": str(Fraction(1, length)),
        "maximum_growth_rate": str(upper),
        "lower_inequality": {"growth_coefficient": length, "period_coefficient": -1},
        "upper_inequality": {"growth_coefficient": -upper.denominator,
                             "period_coefficient": upper.numerator},
        "lower_tight_walk": witness((0, 1), lower_carries),
        "upper_tight_walk": witness((0, 1) if base <= 4 else (base-2, 1), upper_carries),
        "scope": "All closed endpoint walks, with arbitrary interior carries; necessity only for full families.",
    }
