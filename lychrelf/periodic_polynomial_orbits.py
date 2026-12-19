"""Exact polynomial reversal with periodic digit blocks.

The parameter is q=(base**word_width)**k. Rational coefficient denominators
may divide (base**word_width-1) times powers of the base. Every local
reversal and origin shift is exact; see docs/periodic-polynomial-orbits.md.
"""

from fractions import Fraction
from math import gcd

from .coefficient_orbits import (
    _base, _count, _denominator_exponent, _reverse_and_width, _serialize,
)
from .polynomial_orbits import _exclusion, _rescale, _return


def _coefficients(values):
    if isinstance(values, (str, bytes)):
        raise TypeError("coefficients must be a sequence of exact values")
    values = tuple(values)
    if len(values) < 2:
        raise ValueError("a polynomial of positive degree is required")
    if any(isinstance(v, bool) or not isinstance(v, (int, str, Fraction)) for v in values):
        raise TypeError("use integers, rational strings, or Fractions")
    values = tuple(map(Fraction, values))
    if values[0] <= 0:
        raise ValueError("the leading coefficient must be positive")
    return values


def _fixed_reverse(value, base, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = result * base + digit
    assert value == 0
    return result


def _blocks(values):
    """Split low-first into lambda*q+constant with rational carries."""
    carry = Fraction(0)
    blocks = []
    for coefficient in reversed(values[1:]):
        constant = coefficient - carry
        outgoing = (-constant) % 1
        if not outgoing and constant < 0:
            outgoing = Fraction(1)
        assert (constant + outgoing).denominator == 1
        blocks.append((outgoing, constant))
        carry = outgoing
    head = values[0] - carry
    assert head.denominator == 1
    return blocks, int(head)


def _normalizing_shift(values, block_base):
    shift = 0
    degree = len(values) - 1
    for index, value in enumerate(values):
        residual = value.denominator
        while (common := gcd(residual, block_base)) > 1:
            residual //= common
        if (block_base - 1) % residual:
            raise ValueError("coprime coefficient denominator must divide base**word_width-1")
        supported = value.denominator // residual
        power = degree - index
        if not power:
            if supported != 1:
                raise ValueError("constant denominator must be coprime to the base")
        else:
            exponent = _denominator_exponent(supported, block_base)
            shift = max(shift, (exponent + power - 1) // power)
    normalized = _rescale(values, block_base, shift)
    if sum(normalized).denominator != 1:
        raise ValueError("polynomial is not integral on this parameter residue class")
    if _blocks(normalized)[1] < 1:
        shift += 1
    assert _blocks(_rescale(values, block_base, shift))[1] >= 1
    return shift


def _reverse_normalized(values, base, word_width):
    block_base = base**word_width
    blocks, head = _blocks(values)
    assert head >= 1
    reverse_head, head_width = _reverse_and_width(head, base)
    terms, records = [], []
    minimum = 0
    for outgoing, constant in blocks:
        repeated = outgoing * (block_base - 1)
        assert repeated.denominator == 1 and 0 <= repeated < block_base
        repeated = int(repeated)
        reversed_digit = _fixed_reverse(repeated, base, word_width)
        reversed_fraction = Fraction(reversed_digit, block_base - 1)
        width, place = 0, 1
        while not 0 <= outgoing * place + constant < place:
            width += 1
            place *= block_base
        tail = outgoing * place + constant
        assert tail.denominator == 1
        tail = int(tail)
        reverse_tail = _fixed_reverse(tail, base, word_width * width)
        alpha = (reverse_tail + reversed_fraction) / place
        beta = -reversed_fraction
        terms.append((alpha, beta))
        minimum = max(minimum, width)
        records.append({
            "outgoing_rational_carry": str(outgoing),
            "constant": str(constant),
            "repeated_word_value": repeated,
            "reversed_word_value": reversed_digit,
            "fixed_tail_block_width": width,
            "fixed_tail_value": tail,
            "fixed_width_reversed_tail": reverse_tail,
            "reverse_linear_coefficients": [str(alpha), str(beta)],
        })
    place = base**head_width
    reversal = (place*terms[0][0],)
    reversal += tuple(place*(terms[i][0]+terms[i-1][1]) for i in range(1, len(terms)))
    reversal += (reverse_head+place*terms[-1][1],)
    proof = {"input_coefficients": _serialize(values),
             "reverse_coefficients": _serialize(reversal),
             "blocks_low_first": records, "high_block": head,
             "high_block_width": head_width, "reversed_high_block": reverse_head,
             "minimum_parameter": minimum,
             "identity": "exact_periodic_fixed_width_block_reversal"}
    return reversal, proof


def reverse_periodic_polynomial(base, coefficients, *, word_width=1):
    """Derive the exact reversal on a stated periodic parameter progression."""
    _base(base)
    _count(word_width, "word_width", 1)
    original = _coefficients(coefficients)
    block_base = base**word_width
    shift = _normalizing_shift(original, block_base)
    normalized = _rescale(original, block_base, shift)
    reversal, proof = _reverse_normalized(normalized, base, word_width)
    return {"status": "derived_exact_periodic_polynomial_reversal",
            "base": base, "word_width": word_width, "parameter_base": block_base,
            "degree": len(original)-1,
            "input_coefficients": _serialize(original),
            "normalized_coefficients": _serialize(normalized),
            "reverse_coefficients": _serialize(reversal),
            "parameter_origin_shift": shift,
            "minimum_parameter": proof["minimum_parameter"],
            "minimum_original_parameter": shift+proof["minimum_parameter"],
            "derivation": proof}


def explore_periodic_polynomial(base, coefficients, *, word_width=1, max_steps=64, min_k=0):
    """Certify a scaled return, keeping all phases on one common domain."""
    _base(base)
    _count(word_width, "word_width", 1)
    _count(max_steps, "max_steps", 1)
    _count(min_k, "min_k")
    original = _coefficients(coefficients)
    block_base = base**word_width
    _normalizing_shift(original, block_base)
    states, reversals, proofs = [original], [], []
    origin, events, cycle, palindrome = 0, [], None, None
    for step in range(max_steps):
        shift = _normalizing_shift(states[-1], block_base)
        if shift:
            origin += shift
            states = [_rescale(v, block_base, shift) for v in states]
            reversals = [_rescale(v, block_base, shift) for v in reversals]
            events.append({"before_step": step, "additional_shift": shift,
                           "cumulative_shift": origin})
        current = states[-1]
        reversal, proof = _reverse_normalized(current, base, word_width)
        proof["parameter_origin_shift"] = origin
        proofs.append(proof)
        reversals.append(reversal)
        successor = tuple(a+b for a, b in zip(current, reversal))
        states.append(successor)
        if current == reversal:
            palindrome = step
            break
        for start, earlier in enumerate(states[:-1]):
            growth = _return(earlier, successor, block_base)
            if growth is not None:
                cycle = {"start_step": start, "return_step": step+1,
                         "period": step+1-start, "parameter_growth": growth}
                break
        if cycle:
            break
    lower = max(0, min_k-origin)
    phases = []
    for step, (reversal, proof) in enumerate(zip(reversals, proofs)):
        later_shift = origin-proof["parameter_origin_shift"]
        domain = max(0, proof["minimum_parameter"]-later_shift)
        exclusion = _exclusion(states[step], reversal, block_base)
        phase_lower = max(domain, exclusion.get("minimum_parameter", 0))
        lower = max(lower, phase_lower)
        phases.append({"step": step, "coefficients": _serialize(states[step]),
                       "reverse_coefficients": _serialize(reversal),
                       "successor_coefficients": _serialize(states[step+1]),
                       "minimum_parameter": phase_lower,
                       "derivation": proof, "additional_shift_since_derivation": later_shift,
                       "nonpalindrome": exclusion})
    if cycle:
        assert all(row["nonpalindrome"]["verified"] for row in phases)
    return {"status": ("identically_palindromic_phase" if palindrome is not None else
                       "verified_periodic_polynomial_family" if cycle else "no_return_within_limit"),
            "base": base, "word_width": word_width, "parameter_base": block_base,
            "degree": len(original)-1, "input_coefficients": _serialize(original),
            "input_minimum_parameter": min_k, "parameter_origin_shift": origin,
            "parameter": "original q = parameter_base**origin * Q; Q=parameter_base**k",
            "minimum_parameter": lower, "minimum_original_parameter": lower+origin,
            "requested_max_steps": max_steps, "transitions_derived": len(phases),
            "origin_shift_events": events, "phases": phases,
            "final_coefficients": _serialize(states[-1]), "cycle": cycle,
            "palindromic_phase": palindrome,
            "specific_seed_verified": False,
            "proof_document": "docs/periodic-polynomial-orbits.md",
            "scope": "Only the stated parameter progression and fixed common domain; finite unclosed paths are unresolved."}
