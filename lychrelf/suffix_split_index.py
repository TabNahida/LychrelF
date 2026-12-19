"""Elementary all-index bounds for rationally split suffix columns.

The theorem applies after the primitive conic gives a bound on |C_n|.
No index cutoff, divisor enumeration, or modular-orbit assumption is used.
"""

from math import isqrt


def lucas_u(index):
    """Return U_index for U_0=0, U_1=1, U_(m+2)=U_(m+1)-4U_m."""
    if type(index) is not int or index < 0:
        raise ValueError("a nonnegative integer Lucas index is required")
    previous, current = 0, 1
    for _ in range(index):
        previous, current = current, current-4*previous
    return previous


def lucas_numerator(length, parity, r, index):
    """Canonical C_n in the all-length first-edge lattice j=4r."""
    if type(length) is not int or length < 2 or parity not in ("odd", "even"):
        raise ValueError("a canonical parity and suffix length at least two are required")
    if type(r) is not int or type(index) is not int or index < 0:
        raise ValueError("integer r and nonnegative index are required")
    if parity == "odd":
        central = -lucas_u(2*(index+length+2))
    else:
        central = lucas_u(2*(index+length+1)+1)
    return central+64*r*4**index


def split_index_bound(length, parity, r, numerator_bound):
    """Bound every n>=0 with |C_n|<=numerator_bound, if the column splits.

    Return None for a nonsquare discriminant. A maximum_index of -1
    means that the exact growth inequality excludes every nonnegative n.
    """
    if type(length) is not int or length < 2 or parity not in ("odd", "even"):
        raise ValueError("a canonical parity and suffix length at least two are required")
    if type(r) is not int or type(numerator_bound) is not int or numerator_bound < 1:
        raise ValueError("integer r and positive integer numerator bound required")
    L = 4**length
    discriminant = L*L-(60 if parity == "odd" else 240)*r*r
    if discriminant < 0:
        return None
    square_root = isqrt(discriminant)
    if square_root*square_root != discriminant:
        return None
    # Neither 60 nor 240 is a rational square, so this cannot vanish.
    assert square_root > 0
    B = numerator_bound
    if r == 0:
        if parity == "odd":
            coefficient, offset, right = 1, length+3, 15*B*B+1
        else:
            coefficient, offset, right = 8, length+1, 5*B*B+3
    elif parity == "odd":
        coefficient, offset = square_root*square_root, length+3
        right = 8*L**3*(L+square_root)*B*B
    else:
        coefficient, offset = square_root*square_root, length+1
        right = 5*L**3*(L+square_root)*B*B
    maximum, left = -1, coefficient*4**offset
    while left <= right:
        maximum += 1
        left *= 4
    return {"length": length, "parity": parity, "r": r,
            "discriminant": discriminant, "square_root": square_root,
            "absolute_numerator_bound": B, "left_coefficient": coefficient,
            "power_offset": offset, "right_hand_side": right,
            "maximum_index": maximum, "first_excluded_left_hand_side": left,
            "inequality": "left_coefficient*4^(n+power_offset)<=right_hand_side"}
