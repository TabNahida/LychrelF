"""Canonical primitive conics for every finite genuine center suffix.

The input checks recognize the proved row and offset congruences. They do
not recognize carry words, digit feasibility, or ordinary Lychrel seeds.
"""

from math import gcd


def center_row(length, parity):
    """Return the canonical residual row, retaining the last even edge."""
    if type(length) is not int or parity not in ("odd", "even"):
        raise ValueError("integer length and odd/even parity required")
    if length < (parity == "even"):
        raise ValueError("odd length must be nonnegative; even length positive")
    a, c = (-1, 4) if parity == "odd" else (-7, -2)
    for _ in range(length - (parity == "even")):
        a, c = -3*a+2*c, -2*a-4*c
    return a, c


def canonical_conic(form, length, parity):
    """Return the primitive canonical conic and its nonzero odd constant.

    No normalization of the C,D recurrence is necessary: every consecutive
    C triple has gcd one. The raw conic has content exactly 225. The final
    constant is always 1 modulo three and divisible by 25.
    """
    if len(form) != 4 or any(type(x) is not int for x in form):
        raise ValueError("four integer canonical coefficients required")
    a, c, d, e = form
    if (a, c) != center_row(length, parity) or (d+e) % 15:
        raise ValueError("canonical center row and modulo-fifteen offsets required")
    shift = (2*a+8*c)//15
    j, h, u = d+shift, e-shift, (d+e)//15
    quadratic = j*j-9*j*u+24*u*u
    constant = 19200*quadratic - (800 if parity == "odd" else 200)*16**length
    coefficients = (38, -29, 8, 16*(-76*j+29*h),
                    16*(29*j-16*h), constant)
    initial = ((a+10*c+16*d, -2*a-4*c+16*e),
               (9*a+26*c+64*d, -18*a-52*c+64*e),
               (49*a+170*c+256*d, 30*a-84*c+256*e))
    assert gcd(*(pair[0] for pair in initial)) == 1
    assert constant % 3 == 1 and constant % 25 == 0
    odd = abs(constant)
    valuation = 0
    while odd % 2 == 0:
        odd //= 2
        valuation += 1
    return {"initial_pairs": initial, "row_gcd": 1, "pair_common_factor": 1,
            "raw_conic_content": 225, "primitive_conic_coefficients": coefficients,
            "j": j, "u": u, "positive_quadratic": quadratic,
            "constant_two_valuation": valuation, "primitive_odd_constant": odd}
