"""Exact same-origin boundary dynamics for one growing constant-digit run.

Values have the form A*q+C, q=base**k. The coefficient denominators may
divide (base-1) times a power of the base, while C's denominator must divide
base-1. All reversal formulas keep the original q unchanged. Canonical
finite ends and one growing digit are derived algebraically, without digit
samples or coefficient interpolation. See docs/one-run-boundary-dynamics.md.
"""

from fractions import Fraction
from math import gcd


def _integer(value, name, minimum):
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} must be an integer")
    if value < minimum:
        raise ValueError(f"{name} must be at least {minimum}")


def _fraction(value):
    if isinstance(value, bool) or not isinstance(value, (int, str, Fraction)):
        raise TypeError("coefficients must be integers, Fractions, or exact rational strings")
    return Fraction(value)


def _power(base, exponent):
    return Fraction(base**exponent) if exponent >= 0 else Fraction(1, base**(-exponent))


def _digits(number, base, width=None):
    word = []
    while number:
        number, digit = divmod(number, base)
        word.append(digit)
    word.reverse()
    if width is not None:
        if len(word) > width:
            raise ValueError("number exceeds its stated fixed width")
        word = [0] * (width - len(word)) + word
    return word


def _value(word, base):
    result = 0
    for digit in word:
        result = result * base + digit
    return result


def canonical_one_run(base, leading, constant):
    """Derive U d**(k-r-t) Z and its domain from exact linear coefficients.

    The returned origin exponent r may be negative. It describes a canonical
    boundary decomposition only: all input and output coefficients still use
    the same original q=base**k. U may be empty, d may be zero or base-1, and
    Z retains its full fixed width t including leading zeros. The sufficient
    domain requires the growing run to contain at least one digit.
    """
    _integer(base, "base", 2)
    a, c = _fraction(leading), _fraction(constant)
    if a <= 0:
        raise ValueError("leading coefficient must be positive")
    if (base - 1) % c.denominator:
        raise ValueError("constant denominator must divide base-1")
    scaled = a * (base - 1)
    r = 0
    while scaled.denominator != 1:
        if gcd(scaled.denominator, base) == 1:
            raise ValueError("leading denominator must divide (base-1) times a power of the base")
        scaled *= base
        r += 1
    numerator = int(scaled)
    while numerator % base == 0:
        numerator //= base
        r -= 1
    head, digit = divmod(numerator, base - 1)
    alpha = Fraction(digit, base - 1)
    if digit == 0 and c < 0:
        head -= 1
        digit = base - 1
        alpha = Fraction(1)
    if (alpha + c).denominator != 1:
        raise ValueError("A*base**k+C must be integral for all sufficiently large k")
    t, place = 0, 1
    while not 0 <= alpha * place + c < place:
        t += 1
        place *= base
    tail = int(alpha * place + c)
    prefix = _digits(head, base)
    suffix = _digits(tail, base, t)
    if prefix:
        assert prefix[-1] != digit
    else:
        assert digit > 0
    if suffix:
        assert suffix[0] != digit
    return {
        "base": base, "leading_coefficient": str(a), "constant_coefficient": str(c),
        "boundary_origin_exponent": r, "prefix_value": head,
        "prefix_digits_most_first": prefix, "prefix_width": len(prefix),
        "bulk_digit": digit, "bulk_fraction": str(alpha),
        "suffix_value": tail, "suffix_width": t, "suffix_digits_most_first": suffix,
        "run_length": {"parameter_coefficient": 1, "constant": -r-t},
        "total_digit_length": {"parameter_coefficient": 1, "constant": len(prefix)-r},
        "minimum_parameter": max(0, r + t + 1),
        "parameter_origin_changed": False,
    }


def reverse_one_run_coefficients(base, leading, constant):
    """Derive R_base(A*q+C)=A_R*q+C_R on an explicit fixed domain."""
    boundary = canonical_one_run(base, leading, constant)
    alpha = Fraction(boundary["bulk_fraction"])
    r, t, h = (boundary[key] for key in
               ("boundary_origin_exponent", "suffix_width", "prefix_width"))
    reverse_head = _value(boundary["prefix_digits_most_first"][::-1], base)
    reverse_tail = _value(boundary["suffix_digits_most_first"][::-1], base)
    ar = _power(base, h-r-t) * (reverse_tail + alpha)
    cr = Fraction(reverse_head) - alpha * base**h
    return {"status": "derived_exact_one_run_reversal", "base": base,
            "input_coefficients": [str(_fraction(leading)), str(_fraction(constant))],
            "reverse_coefficients": [str(ar), str(cr)],
            "minimum_parameter": boundary["minimum_parameter"],
            "boundary": boundary, "reversed_prefix_value": reverse_head,
            "reversed_suffix_value": reverse_tail,
            "parameter": "q=base**k; k is an integer on the stated domain; original q unchanged",
            "derivation": "fixed_width_word_reversal_without_samples"}


def _power_exponent(base, value):
    if value.denominator != 1 or value < 1:
        return None
    integer, exponent = value.numerator, 0
    while integer > 1 and integer % base == 0:
        integer //= base
        exponent += 1
    return exponent if integer == 1 else None


def _nonpalindrome(base, coefficients, reversal):
    slope, constant = [x-y for x, y in zip(coefficients, reversal)]
    result = {"difference_coefficients": [str(slope), str(constant)],
              "minimum_parameter": 0}
    if slope == 0:
        return {**result, "verified": constant != 0,
                "reason": "nonzero_constant_difference" if constant else "identically_palindromic"}
    root = -constant / slope
    exponent = _power_exponent(base, root)
    result.update(verified=True, unique_rational_root=str(root),
                  reason="root_is_not_a_nonnegative_base_power")
    if exponent is not None:
        result.update(reason="exclude_one_exact_parameter_below_reported_domain",
                      excluded_parameter=exponent, minimum_parameter=exponent+1)
    return result


def one_run_bulk_constraints(base, digit):
    """Give necessary conditions for a growing constant-run boundary cycle.

    Extreme digits are absorbing and have a strictly monotone constant
    coefficient. A nonextreme bulk follows doubling modulo base-1. These
    facts exclude every such cycle when base-1 is a power of two, but do
    not exclude Lychrel numbers or trajectories with unbounded boundaries.
    """
    _integer(base, "base", 2)
    _integer(digit, "digit", 0)
    if digit >= base:
        raise ValueError("digit must be less than base")
    n = base - 1
    odd_part = n
    while odd_part % 2 == 0:
        odd_part //= 2
    result = {"base": base, "digit": digit,
              "base_minus_one_odd_part": odd_part,
              "all_growing_one_run_boundary_cycles_excluded": odd_part == 1,
              "scope": "constant_digit_one_run_boundary_recurrences"}
    if digit in (0, n):
        return {**result, "can_be_on_boundary_cycle": False,
                "reason": "absorbing_extreme_digit_with_strictly_monotone_constant",
                "constant_direction": "increasing" if digit == 0 else "decreasing",
                "transient_doublings": 0, "eventual_bulk": "extreme"}
    modulus = n // gcd(digit, n)
    reduced_odd, transient = modulus, 0
    while reduced_odd % 2 == 0:
        reduced_odd //= 2
        transient += 1
    result.update(reduced_modulus=modulus, transient_doublings=transient,
                  reduced_odd_part=reduced_odd, can_be_on_boundary_cycle=transient == 0)
    if reduced_odd == 1:
        return {**result, "eventual_bulk": "extreme",
                "reason": "bulk_reaches_an_absorbing_extreme_digit"}
    residue, period = 2 % reduced_odd, 1
    while residue != 1:
        residue = 2 * residue % reduced_odd
        period += 1
    return {**result, "eventual_bulk": "nonextreme_cycle",
            "eventual_minimum_bulk_period": period,
            "boundary_period_must_be_multiple_of": period if transient == 0 else None,
            "reason": "bulk_filter_only_boundary_closure_still_required"}


def explore_one_run_boundaries(base, leading, constant, *, max_steps=128, min_k=0):
    """Seek a growing boundary return without changing the parameter origin.

    A successful result proves a nonpalindromic family on the explicitly
    reported common k-domain, including any symbolic preperiod. A bounded
    nonreturn is only a finite list of exact identities. No scalar seed or
    entry path is certified by this function.
    """
    _integer(max_steps, "max_steps", 1)
    _integer(min_k, "min_k", 0)
    a, c = _fraction(leading), _fraction(constant)
    canonical_one_run(base, a, c)  # Validate before entering the loop.
    original = (a, c)
    states, checks, seen = [(a, c)], [], {}
    common_minimum = min_k
    cycle = None
    status = "no_boundary_return_within_limit"
    reason = "No exact repeated boundary state was found within the transition bound."
    final_boundary = None
    for step in range(max_steps + 1):
        boundary = canonical_one_run(base, a, c)
        final_boundary = boundary
        common_minimum = max(common_minimum, boundary["minimum_parameter"])
        key = (boundary["prefix_value"], boundary["bulk_digit"],
               boundary["suffix_value"], boundary["suffix_width"])
        for earlier, prior_r in seen.get(key, []):
            growth = prior_r - boundary["boundary_origin_exponent"]
            if growth < 1:
                continue
            assert c == states[earlier][1]
            assert a == states[earlier][0] * base**growth
            cycle = {"start_step": earlier, "return_step": step,
                     "period": step-earlier, "parameter_growth": growth,
                     "same_boundary_state": list(key),
                     "first_origin_exponent": prior_r,
                     "return_origin_exponent": boundary["boundary_origin_exponent"]}
            status = "verified_one_run_boundary_family"
            reason = "Exact same-origin reversals, a growing boundary return, and all nonpalindrome exclusions hold on one common domain."
            break
        if cycle is not None or step == max_steps:
            break
        seen.setdefault(key, []).append((step, boundary["boundary_origin_exponent"]))
        proof = reverse_one_run_coefficients(base, a, c)
        reversal = tuple(Fraction(x) for x in proof["reverse_coefficients"])
        exclusion = _nonpalindrome(base, (a, c), reversal)
        phase_minimum = max(proof["minimum_parameter"], exclusion["minimum_parameter"])
        common_minimum = max(common_minimum, phase_minimum)
        successor = (a+reversal[0], c+reversal[1])
        next_boundary = canonical_one_run(base, *successor)
        r = boundary["boundary_origin_exponent"]
        length_increment = (next_boundary["total_digit_length"]["constant"]
                            - boundary["total_digit_length"]["constant"])
        assert length_increment in (0, 1)
        boundary_transition = {
            "local_leading_coefficient": str(successor[0] * _power(base, r)),
            "next_constant_coefficient": str(successor[1]),
            "origin_exponent_increment": next_boundary["boundary_origin_exponent"] - r,
            "total_digit_length_increment": length_increment,
            "overflow": bool(length_increment),
            "next_boundary_state": [next_boundary[key] for key in
                                    ("prefix_value", "bulk_digit", "suffix_value", "suffix_width")],
        }
        checks.append({"step": step, "coefficients": [str(a), str(c)],
                       "reverse_coefficients": proof["reverse_coefficients"],
                       "successor_coefficients": [str(x) for x in successor],
                       "derivation": proof, "nonpalindrome": exclusion,
                       "boundary_transition": boundary_transition,
                       "minimum_parameter": phase_minimum})
        states.append(successor)
        if not exclusion["verified"]:
            status = "identically_palindromic_phase"
            reason = "A reached phase equals its reversal identically on the recorded domain."
            break
        a, c = successor
    return {
        "status": status, "reason": reason, "base": base,
        "input_coefficients": [str(x) for x in original], "coefficient_order": [1, 0],
        "parameter": "q=base**k; the same original q is retained in every phase",
        "parameter_origin_changed": False, "minimum_parameter": common_minimum,
        "initial_bulk_constraints": one_run_bulk_constraints(
            base, canonical_one_run(base, *original)["bulk_digit"]),
        "requested_max_steps": max_steps, "transitions_derived": len(checks),
        "phase_checks": checks, "cycle": cycle,
        "last_derived_coefficients": [str(x) for x in states[-1]],
        "final_inspected_step": step,
        "final_inspected_coefficients": [str(a), str(c)],
        "final_inspected_boundary": final_boundary,
        "scope": "linear_coefficient_family_on_reported_common_domain",
        "specific_seed_verified": False, "formal_proof_kernel": False,
        "proof_document": "docs/one-run-boundary-dynamics.md",
        "limitations": ["A finite boundary trace without a growing return is not an infinite-step certificate.",
                        "Boundary widths are not proved globally bounded.",
                        "No separately supplied scalar seed is bound to this certificate."],
    }
