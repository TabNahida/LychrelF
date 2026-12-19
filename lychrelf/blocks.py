"""Exact certificates for families built from repeated fixed digit words.

Every phase is a concatenation of segments U**(u + v*m), with an integer
parameter m >= 0, a nonempty most-significant-first word U, u >= 1, and
v >= 0.  The first word starts with a nonzero digit, so every phase is a
canonical numeral.  Words and segment boundaries need not be primitive
or unique: only their concatenated digit sequence matters.

Polynomial construction
-----------------------
Let b be the base, q = b**m, l the fixed width of U, and K its numerical
value, including any leading zeros in that width.  Write

    F(q) = b**(l*u) * q**(l*v).

The geometric series for the repeated word gives the exact value

    value(U**(u + v*m)) = K * (F(q) - 1) / (b**l - 1).

Appending this segment to an existing prefix P therefore replaces P by
P*F + K*(F - 1)/(b**l - 1), a polynomial over the rationals.  All
coefficients are computed with Fraction.  Reversal reverses segment
order AND the digits in each word; it retains each word's fixed width.
In particular, leading zeros in the reversed word are never discarded
when computing a segment's shift or geometric denominator.

For phase polynomials P_j and their reversals R_j, exact coefficient
equality P_j + R_j = P_(j+1) proves an ordinary transition for every m.
The last transition must equal P_0(b*q), because the next cycle replaces
m by m + 1.  These are identities, not finite interpolation checks.

Non-palindromicity for every parameter
--------------------------------------
Set D = P - R.  Since the original numeral is canonical, a palindrome is
equivalent to D(b**m) = 0, even when its reversal has leading zeros.  If D
is identically zero the phase is always palindromic; a nonzero constant
is never zero.  Otherwise let d >= 1 be its degree, A = abs(a_d), and
S = sum(abs(a_i) for i < d).  For every real q >= 1,

    abs(sum(a_i*q**i for i < d)) <= S*q**(d - 1).

Thus q > S/A makes the leading term strictly dominate all lower terms.
The integer bound B = 2 + ceil(S/A) is sufficient: D(q) cannot vanish
for q >= B.  We evaluate D(b**m) exactly for the finitely many m >= 0
with b**m < B.  This proves non-palindromicity over the entire parameter
range, or supplies an exact parameter at which the phase is palindromic.

A successful certificate applies to the growing family only; a seed's
finite entry path must be checked separately.  This is exact symbolic
arithmetic in Python, not a formally verified theorem-prover kernel.
"""

from fractions import Fraction

from .certificates import Polynomial, _add_term, _integer, _serialized


def _block_polynomial(base: int, segments: list[dict], *,
                      reverse: bool = False) -> Polynomial:
    """Apply the fixed-width geometric-series construction to all segments."""
    ordered = reversed(segments) if reverse else segments
    polynomial: Polynomial = {}
    for segment in ordered:
        word = segment["word"]
        width = len(word)
        value = 0
        for digit in reversed(word) if reverse else word:
            value = value * base + digit
        factor = base ** (width * segment["initial_repeats"])
        power = width * segment["growth_per_cycle"]
        polynomial = {old_power + power: coefficient * factor
                      for old_power, coefficient in polynomial.items()}
        unit = Fraction(value, base**width - 1)
        _add_term(polynomial, power, unit * factor)
        _add_term(polynomial, 0, -unit)
    return polynomial


def _evaluate(polynomial: Polynomial, q: int) -> Fraction:
    """Evaluate a sparse polynomial with exact rational arithmetic."""
    return sum((coefficient * q**power
                for power, coefficient in polynomial.items()), Fraction(0))


def _nonpalindrome_polynomial(base: int, difference: Polynomial) -> dict:
    """Prove D(base**m) != 0, or exhibit a nonnegative integer parameter."""
    evidence = {
        "verified": False,
        "method": "exact_integer_dominance_bound",
        "difference_polynomial": _serialized(difference),
        "evaluations": [],
    }
    if not difference:
        evidence.update(reason="palindrome_for_every_parameter", palindromic_parameter=0)
        return evidence
    degree = max(difference)
    evidence["degree"] = degree
    if degree == 0:
        evidence.update(verified=True, reason="nonzero_constant_difference")
        return evidence
    leading_abs = abs(difference[degree])
    lower_abs_sum = sum((abs(coefficient) for power, coefficient in difference.items()
                         if power < degree), Fraction(0))
    ratio = lower_abs_sum / leading_abs
    ceiling = (ratio.numerator + ratio.denominator - 1) // ratio.denominator
    bound = 2 + ceiling
    evidence.update(
        leading_coefficient_absolute=str(leading_abs),
        lower_coefficient_absolute_sum=str(lower_abs_sum),
        integer_root_bound=bound,
        bound_formula="2 + ceil(sum(abs(lower coefficients)) / abs(leading coefficient))",
        beyond_bound="For q >= B, the leading term strictly dominates all lower terms.",
    )
    q, parameter = 1, 0
    while q < bound:
        value = _evaluate(difference, q)
        evidence["evaluations"].append({
            "parameter": parameter, "q": str(q), "difference": str(value),
        })
        if not value:
            evidence.update(reason="palindrome_at_nonnegative_integer_parameter",
                            palindromic_parameter=parameter)
            return evidence
        q *= base
        parameter += 1
    evidence.update(verified=True, reason="dominance_bound_and_exact_parameter_checks",
                    first_q_at_or_above_bound=str(q), checked_parameter_count=parameter)
    return evidence


def verify_block_family(base: int, phases: list[dict]) -> dict:
    """Verify every transition and non-palindromicity of a growing block family.

    A phase is ``{'segments': [...], 'phase': optional_index}``, with each
    segment containing ``word`` (a nonempty list of most-first digits),
    ``initial_repeats`` (an integer >= 1), and ``growth_per_cycle`` (an
    integer >= 0).  Boolean values do not count as integers.  At least one
    segment must grow.  Invalid input or a failed obligation returns
    ``not_verified`` with a reason; no finite match alone is certified.

    The JSON-compatible output uses sparse polynomial terms in increasing
    power order, with exact rational coefficients represented as strings.
    """
    report = {
        "status": "not_verified",
        "method": "exact_rational_polynomial_identity",
        "nonpalindrome_method": "exact_integer_dominance_bound",
        "scope": "block_family_only",
        "seed_prefix_verified": False,
        "formal_proof_kernel": False,
        "parameter": "integer m >= 0; q = base**m",
        "phase_checks": [],
    }

    def failure(reason: str, **details: object) -> dict:
        report["reason"] = reason
        report.update(details)
        return report

    if not _integer(base) or base < 2:
        return failure("invalid_base: expected an integer at least 2")
    report["base"] = base
    if not isinstance(phases, list) or not phases:
        return failure("invalid_phases: expected a nonempty list")
    report["period"] = len(phases)
    growing = False
    for index, phase in enumerate(phases):
        if not isinstance(phase, dict):
            return failure("invalid_phase: expected a dictionary", failed_phase=index)
        if "phase" in phase and (not _integer(phase["phase"]) or phase["phase"] != index):
            return failure("invalid_phase_index", failed_phase=index)
        segments = phase.get("segments")
        if not isinstance(segments, list) or not segments:
            return failure("invalid_segments: expected a nonempty list", failed_phase=index)
        for segment_index, segment in enumerate(segments):
            details = {"failed_phase": index, "failed_segment": segment_index}
            if not isinstance(segment, dict):
                return failure("invalid_segment: expected a dictionary", **details)
            word = segment.get("word")
            if not isinstance(word, list) or not word:
                return failure("invalid_word: expected a nonempty digit list", **details)
            if any(not _integer(digit) or not 0 <= digit < base for digit in word):
                return failure("invalid_word_digit", **details)
            if segment_index == 0 and word[0] == 0:
                return failure("invalid_leading_zero", **details)
            initial = segment.get("initial_repeats")
            growth = segment.get("growth_per_cycle")
            if not _integer(initial) or initial < 1:
                return failure("invalid_initial_repeats: expected a positive integer", **details)
            if not _integer(growth) or growth < 0:
                return failure("invalid_growth: expected a nonnegative integer", **details)
            growing = growing or growth > 0
    if not growing:
        return failure("no_growing_block: an infinite growing family is required")

    polynomials = []
    reversals = []
    for index, phase in enumerate(phases):
        polynomial = _block_polynomial(base, phase["segments"])
        reversal = _block_polynomial(base, phase["segments"], reverse=True)
        difference = dict(polynomial)
        for power, coefficient in reversal.items():
            _add_term(difference, power, -coefficient)
        nonpalindrome = _nonpalindrome_polynomial(base, difference)
        report["phase_checks"].append({
            "phase": index,
            "polynomial": _serialized(polynomial),
            "reverse_polynomial": _serialized(reversal),
            "nonpalindrome": nonpalindrome,
        })
        if not nonpalindrome["verified"]:
            return failure("phase_can_be_palindrome", failed_phase=index,
                           palindromic_parameter=nonpalindrome["palindromic_parameter"])
        polynomials.append(polynomial)
        reversals.append(reversal)

    for index, (polynomial, reversal) in enumerate(zip(polynomials, reversals)):
        if index + 1 < len(phases):
            successor = polynomials[index + 1]
        else:
            successor = {power: coefficient * base**power
                         for power, coefficient in polynomials[0].items()}
        difference = dict(polynomial)
        for power, coefficient in reversal.items():
            _add_term(difference, power, coefficient)
        for power, coefficient in successor.items():
            _add_term(difference, power, -coefficient)
        check = report["phase_checks"][index]
        check["successor_polynomial"] = _serialized(successor)
        check["transition_difference"] = _serialized(difference)
        check["transition_verified"] = not difference
        if difference:
            return failure("reverse_add_polynomial_identity_failed", failed_phase=index)

    report["status"] = "verified_symbolic_block_family"
    report["reason"] = (
        "All transitions are polynomial identities and all phases are "
        "nonpalindromic for every integer m >= 0."
    )
    return report
