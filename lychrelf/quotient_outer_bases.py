"""An infinite outer-shell base family in the necessary core residue class.

The quotient construction has minimum outer width 8+12*j. A compatible
returning core is a separate requirement, not supplied by these formulas.
"""


def family_parameters(index):
    """Return exact arithmetic parameters for a nonnegative integer index."""
    if type(index) is not int or index < 0:
        raise ValueError("the family index must be a nonnegative integer")
    width = 8 + 12 * index
    modulus, remainder = divmod(3 * 2 ** width - 1, 13)
    assert remainder == 0
    base = (modulus - 7) // 2
    assert modulus == 2 * base + 7 and base % 12 == 2
    return {"index": index, "base": base, "modulus": modulus,
            "minimum_outer_width": width, "fixed_quotient": 13}


def inverse_three_certificate(index):
    """Finite arithmetic premises of the all-index shortest-shell proof.

    Long earlier exponent ranges are excluded by size; the last three
    target exponents and last four forbidden exponents reduce to fixed
    nonzero integers. No complete multiplicative orbit is enumerated.
    """
    row = family_parameters(index)
    width, modulus = row["minimum_outer_width"], row["modulus"]
    early_absolute_bound = 3 * 2 ** (width - 4) + 1
    assert early_absolute_bound < modulus
    assert pow(-2, width, modulus) * 3 % modulus == 1
    target_remainders = [(-2) ** r - 1 for r in (1, 2, 3)]
    forbidden_remainders = [3 * (-2) ** r + 1 for r in (0, 1, 2, 3)]
    assert all(0 < abs(value) < modulus for value in
               target_remainders + forbidden_remainders)
    return {**row, "early_exponent_maximum": width - 4,
            "early_absolute_bound": early_absolute_bound,
            "late_target_nonzero_remainders": target_remainders,
            "late_forbidden_nonzero_remainders": forbidden_remainders,
            "scope": "Shortest outer shell only; compatible core existence remains separate."}
