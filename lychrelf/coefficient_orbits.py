"""Exact quadratic reverse-and-add orbits, without sample-based inference.

The parameterized value is A*q**2 + B*q + C, q = base**k.  Integer
coefficients admit the three-block reversal proved in
``docs/two-front-dynamics.md``.  Base-power denominators in A and B are
cleared by a common change of parameter origin, applied to every saved
phase.  A successful report proves an infinite parameterized family on an
explicit common domain; it does not check any separately supplied seed.
"""

from fractions import Fraction
from math import gcd


def _base(value):
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError("base must be an integer")
    if value < 2:
        raise ValueError("base must be at least two")


def _count(value, name, minimum=0):
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} must be an integer")
    if value < minimum:
        raise ValueError(f"{name} must be at least {minimum}")


def _triple(coefficients):
    if isinstance(coefficients, (str, bytes)):
        raise TypeError("coefficients must be a sequence of three exact values")
    values = tuple(coefficients)
    if len(values) != 3:
        raise ValueError("coefficients must contain A, B, and C in that order")
    if any(isinstance(x, bool) or not isinstance(x, (int, Fraction, str)) for x in values):
        raise TypeError("coefficients must be integers, Fractions, or exact rational strings")
    result = tuple(Fraction(x) for x in values)
    if result[0] <= 0:
        raise ValueError("the quadratic leading coefficient must be positive")
    if result[2].denominator != 1:
        raise ValueError("the constant coefficient must be integral")
    return result


def _serialize(coefficients):
    return [str(x) for x in coefficients]


def _rescale(coefficients, base, shift):
    power = base**shift
    a, middle, constant = coefficients
    return a * power * power, middle * power, constant


def _denominator_exponent(denominator, base):
    """Smallest e with denominator dividing base**e, or reject the input."""
    exponent = 0
    while denominator != 1:
        divisor = gcd(denominator, base)
        if divisor == 1:
            raise ValueError("coefficient denominators must divide a power of the base")
        denominator //= divisor
        exponent += 1
    return exponent


def _normalization_shift(coefficients, base):
    a, middle, constant = coefficients
    a_exponent = _denominator_exponent(a.denominator, base)
    middle_exponent = _denominator_exponent(middle.denominator, base)
    shift = max((a_exponent + 1) // 2, middle_exponent)
    normalized = _rescale(coefficients, base, shift)
    low_borrow = int(constant < 0)
    middle_borrow = int(normalized[1] - low_borrow < 0)
    if normalized[0] - middle_borrow < 1:
        # Integral positive A is then one. One more shift makes H positive.
        shift += 1
    return shift


def _reverse_and_width(n, base):
    reversal, width = 0, 0
    while n:
        n, digit = divmod(n, base)
        reversal = reversal * base + digit
        width += 1
    return reversal, width


def _sigma(value, base):
    complement = value < 0
    number = -value - 1 if complement else value
    reversal, width = _reverse_and_width(number, base)
    fraction = Fraction(reversal, base**width)
    return 1 - fraction if complement else fraction


def _strict_parameter_bound(base, bound):
    """Least nonnegative K such that base**K is strictly greater than bound."""
    k, power = 0, 1
    while power <= bound:
        k += 1
        power *= base
    return k


def _reverse_integral(coefficients, base):
    if any(x.denominator != 1 for x in coefficients):
        raise AssertionError("the reversal derivation requires integer coefficients")
    a, middle, constant = map(int, coefficients)
    e = int(constant < 0)
    d = middle - e
    f = int(d < 0)
    head = a - f
    if head < 1:
        raise AssertionError("normalization must produce a positive high block")
    reverse_head, width = _reverse_and_width(head, base)
    place = base**width
    reversal = (place * _sigma(constant, base),
                place * (_sigma(d, base) - e),
                Fraction(reverse_head - place * f))
    bound = max(abs(constant), abs(d))
    proof = {
        "input_coefficients": _serialize(coefficients),
        "reverse_coefficients": _serialize(reversal),
        "low_borrow": e,
        "middle_coefficient_after_low_borrow": d,
        "middle_borrow": f,
        "high_block": head,
        "high_block_width": width,
        "strict_q_lower_bound": str(bound),
        "minimum_parameter": _strict_parameter_bound(base, bound),
        "identity": "exact_fixed_width_three_block_reversal",
    }
    return reversal, proof


def reverse_coefficients(base, coefficients):
    """Derive one exact reversal, with an explicit change of q origin.

    ``coefficients`` contains A, B, C in descending degree order. A and B
    may have denominators dividing a power of ``base``; C must be integral.
    If the result reports origin shift s, its normalized input and reversal
    use Q with original q = base**s * Q. The formula holds for
    Q = base**k, k >= minimum_parameter.
    """
    _base(base)
    original = _triple(coefficients)
    shift = _normalization_shift(original, base)
    normalized = _rescale(original, base, shift)
    reversal, derivation = _reverse_integral(normalized, base)
    return {
        "status": "derived_exact_reversal",
        "base": base,
        "input_coefficients": _serialize(original),
        "parameter_origin_shift": shift,
        "normalized_coefficients": _serialize(normalized),
        "reverse_coefficients": _serialize(reversal),
        "minimum_parameter": derivation["minimum_parameter"],
        "minimum_original_parameter": shift + derivation["minimum_parameter"],
        "derivation": derivation,
    }


def _nonpalindrome(coefficients, reversal, base):
    difference = tuple(x - y for x, y in zip(coefficients, reversal))
    nonzero = next((i for i, value in enumerate(difference) if value), None)
    if nonzero is None:
        return {"verified": False, "reason": "identically_palindromic_on_reversal_domain",
                "difference_coefficients": _serialize(difference)}
    degree = 2 - nonzero
    if degree == 0:
        bound = Fraction(0)
    else:
        leading = difference[nonzero]
        bound = 1 + max(abs(value / leading) for value in difference[nonzero + 1:])
    return {
        "verified": True,
        "reason": "nonzero_constant" if degree == 0 else "strict_cauchy_root_bound",
        "difference_coefficients": _serialize(difference),
        "polynomial_degree": degree,
        "root_modulus_upper_bound": str(bound),
        "minimum_parameter": _strict_parameter_bound(base, bound),
    }


def _scaled_return(previous, current, base):
    if previous[2] != current[2]:
        return None
    ratio = current[0] / previous[0]
    if ratio.denominator != 1 or ratio <= 1:
        return None
    remaining, exponent = ratio.numerator, 0
    while remaining > 1 and remaining % base == 0:
        remaining //= base
        exponent += 1
    if remaining != 1 or exponent % 2 or exponent == 0:
        return None
    growth = exponent // 2
    if current[1] != previous[1] * base**growth:
        return None
    return growth


def explore_coefficient_orbit(base, coefficients, *, max_steps=128, min_k=0):
    """Find and prove a scaled coefficient return on a common parameter domain.

    A returned ``verified_coefficient_family`` proves that every initial
    value at original q=base**k, k>=minimum_original_parameter, is positive
    and avoids palindromes forever. It is a coefficient-family certificate,
    not a claim that a separately supplied integer seed reaches this family.

    Every origin shift rescales *all* saved states and reversals. Each phase
    retains its unmodified derivation and origin so the final common-domain
    bounds can be reconstructed exactly. Failed or bounded searches never
    acquire a family-certificate status.
    """
    _base(base)
    _count(max_steps, "max_steps", 1)
    _count(min_k, "min_k")
    original = _triple(coefficients)
    # Reject unsupported denominators even if a bounded search stops early.
    _normalization_shift(original, base)
    states, reversals, derivations = [original], [], []
    origin_shift, shift_events = 0, []
    cycle, palindromic_phase = None, None

    for step in range(max_steps):
        additional_shift = _normalization_shift(states[-1], base)
        if additional_shift:
            states = [_rescale(value, base, additional_shift) for value in states]
            reversals = [_rescale(value, base, additional_shift) for value in reversals]
            origin_shift += additional_shift
            shift_events.append({"before_step": step, "additional_shift": additional_shift,
                                 "cumulative_shift": origin_shift})
        current = states[-1]
        reversal, derivation = _reverse_integral(current, base)
        derivation["parameter_origin_shift"] = origin_shift
        derivations.append(derivation)
        reversals.append(reversal)
        successor = tuple(x + y for x, y in zip(current, reversal))
        states.append(successor)
        if current == reversal:
            palindromic_phase = step
            break
        for start, previous in enumerate(states[:-1]):
            growth = _scaled_return(previous, successor, base)
            if growth is not None:
                cycle = {"start_step": start, "return_step": step + 1,
                         "period": step + 1 - start, "parameter_growth": growth}
                break
        if cycle is not None:
            break

    minimum_parameter = max(0, min_k - origin_shift)
    phases = []
    for step, (reversal, derivation) in enumerate(zip(reversals, derivations)):
        further_shift = origin_shift - derivation["parameter_origin_shift"]
        reversal_minimum = max(0, derivation["minimum_parameter"] - further_shift)
        exclusion = _nonpalindrome(states[step], reversal, base)
        phase_minimum = max(reversal_minimum, exclusion.get("minimum_parameter", 0))
        minimum_parameter = max(minimum_parameter, phase_minimum)
        phases.append({
            "step": step,
            "coefficients": _serialize(states[step]),
            "reverse_coefficients": _serialize(reversal),
            "successor_coefficients": _serialize(states[step + 1]),
            "minimum_parameter": phase_minimum,
            "reversal_minimum_parameter": reversal_minimum,
            "additional_shift_since_derivation": further_shift,
            "derivation": derivation,
            "nonpalindrome": exclusion,
        })

    status = "no_return_within_limit"
    reason = "No exact scaled return was found within the requested transition count."
    if palindromic_phase is not None:
        status = "identically_palindromic_phase"
        reason = "A phase equals its reversal throughout the stated common parameter domain."
    elif cycle is not None:
        if not all(phase["nonpalindrome"]["verified"] for phase in phases):
            raise AssertionError("a family certificate requires all phase exclusions")
        status = "verified_coefficient_family"
        reason = "Every reversal and transition is exact; scaled closure and all nonpalindrome bounds hold on one common domain."

    report = {
        "status": status,
        "reason": reason,
        "method": "exact_quadratic_three_block_reversal",
        "scope": "coefficient_family_only",
        "specific_seed_verified": False,
        "seed_prefix_verified": False,
        "formal_proof_kernel": False,
        "base": base,
        "input_coefficients": _serialize(original),
        "input_minimum_parameter": min_k,
        "coefficient_order": [2, 1, 0],
        "parameter": "original q = base**parameter_origin_shift * Q; Q = base**k",
        "parameter_origin_shift": origin_shift,
        "minimum_parameter": minimum_parameter,
        "minimum_original_parameter": origin_shift + minimum_parameter,
        "requested_max_steps": max_steps,
        "transitions_derived": len(phases),
        "origin_shift_events": shift_events,
        "phases": phases,
        "final_coefficients": _serialize(states[-1]),
        "cycle": cycle,
        "palindromic_phase": palindromic_phase,
        "proof_document": "docs/coefficient-orbit-method.md",
        "limitations": [
            "The initial family is covered only at or above minimum_original_parameter.",
            "No separately supplied integer seed or entry path is verified.",
            "Finite paths and origin shifts without an exact closed return do not prove a Lychrel family.",
        ],
    }
    if cycle is not None and status == "verified_coefficient_family":
        report["period"] = cycle["period"]
        report["parameter_growth_per_cycle"] = cycle["parameter_growth"]
    return report
