"""Exact reverse-and-add on polynomial families with any positive degree.

For P(q), q=base**k, integer coefficients split into fixed-width k-digit
blocks after a bounded borrow pass. This generalizes the quadratic method
without fitting sample words. Supported rational denominators divide a
power of the base; the constant coefficient must be integral.
"""

from fractions import Fraction

from .coefficient_orbits import (
    _base, _count, _denominator_exponent, _reverse_and_width, _serialize,
    _sigma, _strict_parameter_bound,
)


def _coefficients(values):
    if isinstance(values, (str, bytes)):
        raise TypeError("coefficients must be a sequence of exact values")
    values = tuple(values)
    if len(values) < 2:
        raise ValueError("a polynomial of positive degree is required")
    if any(isinstance(v, bool) or not isinstance(v, (int, str, Fraction)) for v in values):
        raise TypeError("use integers, exact rational strings, or Fractions")
    result = tuple(map(Fraction, values))
    if result[0] <= 0:
        raise ValueError("the leading coefficient must be positive")
    if result[-1].denominator != 1:
        raise ValueError("the constant coefficient must be integral")
    return result


def _rescale(values, base, shift):
    degree = len(values) - 1
    return tuple(value * base**(shift * (degree-i)) for i, value in enumerate(values))


def _blocks(values):
    """Return low-to-high adjusted coefficients and borrow bits."""
    borrow = 0
    adjusted, borrows = [], [0]
    for coefficient in reversed(values[1:]):
        block = int(coefficient) - borrow
        borrow = int(block < 0)
        adjusted.append(block)
        borrows.append(borrow)
    return adjusted, borrows, int(values[0]) - borrow


def _normalize(values, base):
    degree = len(values) - 1
    shift = max((_denominator_exponent(v.denominator, base) + degree-i-1) // (degree-i)
                for i, v in enumerate(values[:-1]))
    normalized = _rescale(values, base, shift)
    if _blocks(normalized)[2] < 1:
        shift += 1
    return shift


def _reverse_integral(values, base):
    if any(v.denominator != 1 for v in values):
        raise AssertionError("block reversal requires integral coefficients")
    adjusted, borrows, head = _blocks(values)
    if head < 1:
        raise AssertionError("normalization must give a positive high block")
    reverse_head, width = _reverse_and_width(head, base)
    place = base**width
    reversal = tuple(place * (_sigma(block, base) - borrows[i])
                     for i, block in enumerate(adjusted))
    reversal += (Fraction(reverse_head - place * borrows[-1]),)
    bound = max(map(abs, adjusted))
    return reversal, {
        "input_coefficients": _serialize(values),
        "reverse_coefficients": _serialize(reversal),
        "adjusted_low_coefficients_low_first": adjusted,
        "borrow_bits_low_first": borrows,
        "high_block": head, "high_block_width": width,
        "strict_q_lower_bound": str(bound),
        "minimum_parameter": _strict_parameter_bound(base, bound),
        "identity": "exact_fixed_width_multiblock_reversal",
    }


def reverse_polynomial(base, coefficients):
    """Derive one exact reversal, including a common parameter-origin shift."""
    _base(base)
    original = _coefficients(coefficients)
    shift = _normalize(original, base)
    normalized = _rescale(original, base, shift)
    reversal, proof = _reverse_integral(normalized, base)
    return {"status": "derived_exact_polynomial_reversal", "base": base,
            "degree": len(original)-1, "input_coefficients": _serialize(original),
            "normalized_coefficients": _serialize(normalized),
            "reverse_coefficients": _serialize(reversal),
            "parameter_origin_shift": shift,
            "minimum_parameter": proof["minimum_parameter"],
            "minimum_original_parameter": shift + proof["minimum_parameter"],
            "derivation": proof}


def _exclusion(values, reversal, base):
    difference = tuple(a-b for a, b in zip(values, reversal))
    first = next((i for i, c in enumerate(difference) if c), None)
    if first is None:
        return {"verified": False, "reason": "identically_palindromic_on_reversal_domain",
                "difference_coefficients": _serialize(difference)}
    degree = len(values) - 1 - first
    bound = (1 + max(abs(v / difference[first]) for v in difference[first+1:])
             if degree else Fraction(0))
    return {"verified": True,
            "reason": "strict_cauchy_root_bound" if degree else "nonzero_constant",
            "difference_coefficients": _serialize(difference), "polynomial_degree": degree,
            "root_modulus_upper_bound": str(bound),
            "minimum_parameter": _strict_parameter_bound(base, bound)}


def _return(previous, current, base):
    if previous[-1] != current[-1]:
        return None
    ratio = current[0] / previous[0]
    if ratio.denominator != 1 or ratio <= 1:
        return None
    quotient, exponent = ratio.numerator, 0
    while quotient > 1 and quotient % base == 0:
        quotient //= base
        exponent += 1
    degree = len(previous) - 1
    if quotient != 1 or exponent == 0 or exponent % degree:
        return None
    growth = exponent // degree
    return growth if current == _rescale(previous, base, growth) else None


def constant_drift_obstruction(base, coefficients):
    """Prove no eventual scaled return in either invariant sign cone.

    This excludes coefficient recurrences, not Lychrel integers. Common
    parameter-origin changes preserve every coefficient sign and C itself.
    The full proof is in the multi-front coefficient note.
    """
    _base(base)
    values = _coefficients(coefficients)
    _normalize(values, base)  # Check the supported rational domain.
    first = next((i for i, value in enumerate(values[1:], 1) if value), None)
    sign = 0 if first is None else (1 if values[first] > 0 else -1)
    direction = None
    if values[-1] >= 0 and sign >= 0:
        direction = "strictly_increasing"
    elif values[-1] < 0 and sign < 0:
        direction = "strictly_decreasing"
    return {"status": "verified_constant_drift_obstruction" if direction else "not_excluded",
            "constant_direction": direction,
            "leading_lower_power": None if first is None else len(values)-1-first,
            "leading_lower_coefficient": None if first is None else str(values[first]),
            "constant_coefficient": str(values[-1]),
            "scope": "no eventual finite scaled coefficient return; not Lychrel nonexistence",
            "parameter_rescaling_preserves_obstruction": direction is not None}


def explore_polynomial_orbit(base, coefficients, *, max_steps=64, min_k=0):
    """Certify a growing coefficient return on one fixed common domain.

    The initial polynomial degree stays fixed: reversal has at most that
    degree and a nonnegative leading coefficient. A certified result covers
    the whole initial family, including any symbolic prefix, above the
    reported original parameter bound. No separate scalar seed is checked.
    """
    _base(base)
    _count(max_steps, "max_steps", 1)
    _count(min_k, "min_k")
    original = _coefficients(coefficients)
    _normalize(original, base)
    states, reversals, proofs = [original], [], []
    origin, events, cycle, palindromic = 0, [], None, None
    for step in range(max_steps):
        shift = _normalize(states[-1], base)
        if shift:
            origin += shift
            states = [_rescale(v, base, shift) for v in states]
            reversals = [_rescale(v, base, shift) for v in reversals]
            events.append({"before_step": step, "additional_shift": shift,
                           "cumulative_shift": origin})
        current = states[-1]
        reversal, proof = _reverse_integral(current, base)
        proof["parameter_origin_shift"] = origin
        reversals.append(reversal)
        proofs.append(proof)
        successor = tuple(a+b for a, b in zip(current, reversal))
        states.append(successor)
        if current == reversal:
            palindromic = step
            break
        for start, previous in enumerate(states[:-1]):
            growth = _return(previous, successor, base)
            if growth is not None:
                cycle = {"start_step": start, "return_step": step+1,
                         "period": step+1-start, "parameter_growth": growth}
                break
        if cycle is not None:
            break
    lower = max(0, min_k-origin)
    phases = []
    for step, (reversal, proof) in enumerate(zip(reversals, proofs)):
        shift = origin-proof["parameter_origin_shift"]
        local_lower = max(0, proof["minimum_parameter"]-shift)
        exclusion = _exclusion(states[step], reversal, base)
        phase_lower = max(local_lower, exclusion.get("minimum_parameter", 0))
        lower = max(lower, phase_lower)
        phases.append({"step": step, "coefficients": _serialize(states[step]),
                       "reverse_coefficients": _serialize(reversal),
                       "successor_coefficients": _serialize(states[step+1]),
                       "minimum_parameter": phase_lower,
                       "reversal_minimum_parameter": local_lower,
                       "additional_shift_since_derivation": shift,
                       "derivation": proof, "nonpalindrome": exclusion})
    status = ("identically_palindromic_phase" if palindromic is not None else
              "verified_polynomial_family" if cycle is not None else "no_return_within_limit")
    if cycle is not None and not all(p["nonpalindrome"]["verified"] for p in phases):
        raise AssertionError("a cycle certificate requires every phase to avoid palindromes")
    result = {"status": status, "base": base, "degree": len(original)-1,
              "method": "exact_multiblock_polynomial_reversal",
              "scope": "polynomial_family_only", "specific_seed_verified": False,
              "seed_prefix_verified": False, "formal_proof_kernel": False,
              "input_coefficients": _serialize(original), "input_minimum_parameter": min_k,
              "coefficient_order": list(range(len(original)-1, -1, -1)),
              "parameter": "original q = base**parameter_origin_shift * Q; Q=base**k",
              "parameter_origin_shift": origin, "minimum_parameter": lower,
              "minimum_original_parameter": origin+lower,
              "requested_max_steps": max_steps, "transitions_derived": len(phases),
              "origin_shift_events": events, "phases": phases,
              "final_coefficients": _serialize(states[-1]), "cycle": cycle,
              "palindromic_phase": palindromic,
              "proof_document": "docs/multi-front-coefficient-orbits.md",
              "limitations": [
                  "Only the stated fixed common parameter domain is certified.",
                  "A separately supplied scalar seed and its entry path are not checked.",
                  "Denominators not dividing a power of the base are unsupported.",
                  "A finite exact prefix without scaled closure is not an infinite proof."]}
    if cycle is not None:
        result.update(period=cycle["period"], parameter_growth_per_cycle=cycle["parameter_growth"])
    return result
