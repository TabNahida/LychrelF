"""Boundary-independent congruence obstructions for one-run returns."""

from math import gcd


def one_run_growth_congruence(base, bulk_digit, period, growth):
    """Check the necessary digit-sum congruence for a growing return.

    For a family U d**k V, a period-p return increasing k by g implies
    (2**p-1)*N(k) == g*d (mod base-1). Solvability therefore requires
    gcd(2**p-1, base-1) to divide g*d. A passing result is only a
    necessary condition and cannot certify any family.
    """
    if isinstance(base, bool) or not isinstance(base, int) or base < 3:
        raise ValueError("base must be an integer at least three")
    if (isinstance(bulk_digit, bool) or not isinstance(bulk_digit, int)
            or not 1 <= bulk_digit <= base-2):
        raise ValueError("bulk_digit must be a nonextreme integer digit")
    if isinstance(period, bool) or not isinstance(period, int) or period < 1:
        raise ValueError("period must be a positive integer")
    if (isinstance(growth, bool) or not isinstance(growth, int)
            or not 1 <= growth <= period):
        raise ValueError("growth must be an integer from one through period")
    modulus = base-1
    multiplier = pow(2, period, modulus)
    coefficient = (multiplier-1) % modulus
    if coefficient*bulk_digit % modulus:
        raise ValueError("the bulk digit does not return after the stated period")
    divisor = gcd(coefficient, modulus)
    right_side = growth*bulk_digit % modulus
    remainder = right_side % divisor
    excluded = bool(remainder)
    required_multiple = divisor // gcd(divisor, bulk_digit)
    result = {
        "status": ("excluded_by_one_run_growth_congruence" if excluded else
                   "growth_congruence_satisfied_not_a_family_certificate"),
        "base": base, "bulk_digit": bulk_digit, "period": period,
        "parameter_growth": growth, "excluded": excluded,
        "modulus": modulus, "return_multiplier_mod_modulus": multiplier,
        "return_coefficient_mod_modulus": coefficient,
        "solvability_divisor": divisor,
        "growth_times_digit_mod_modulus": right_side,
        "solvability_remainder": remainder,
        "required_growth_multiple": required_multiple,
        "equation": "(2**period - 1) * N(k) == growth * bulk_digit (mod base - 1)",
        "boundary_width_bound": None,
        "scope": "all finite boundaries of a one-constant-run return with these parameters",
        "proof_document": "docs/one-run-reverse-automaton.md",
    }
    if not excluded:
        reduced_modulus = modulus//divisor
        residue = (right_side//divisor*pow(coefficient//divisor, -1, reduced_modulus)
                   % reduced_modulus) if reduced_modulus > 1 else 0
        result["necessary_integer_residue_class"] = {"residue": residue,
                                                      "modulus": reduced_modulus}
    return result
