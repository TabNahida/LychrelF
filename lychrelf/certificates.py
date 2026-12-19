"""Exact symbolic certificates for growing affine run-length families.

A phase is a canonical most-significant-first run encoding whose run
lengths are u + v*m, where u >= 1, v >= 0, and m is any integer >= 0.
Putting q = base**m makes its value a polynomial over the rationals.
Polynomial identities certify every reverse-and-add transition at once.

This module verifies the family only.  A seed's entry path must be checked
separately.  The implementation uses exact arithmetic but is not a formal
theorem-prover kernel.
"""

from fractions import Fraction


Polynomial = dict[int, Fraction]


def _integer(value: object) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _add_term(polynomial: Polynomial, power: int, coefficient: Fraction) -> None:
    value = polynomial.get(power, Fraction(0)) + coefficient
    if value:
        polynomial[power] = value
    else:
        polynomial.pop(power, None)


def _word_polynomial(base: int, digits: list[int], initial: list[int],
                     growth: list[int], *, reverse: bool = False) -> Polynomial:
    """Concatenate runs exactly, retaining zero runs even on reversal."""
    runs = list(zip(digits, initial, growth))
    if reverse:
        runs.reverse()
    polynomial: Polynomial = {}
    for digit, length, delta in runs:
        factor = base**length
        polynomial = {power + delta: coefficient * factor
                      for power, coefficient in polynomial.items()}
        # The run contributes digit * (base**length*q**delta - 1)/(base - 1).
        unit = Fraction(digit, base - 1)
        _add_term(polynomial, delta, unit * factor)
        _add_term(polynomial, 0, -unit)
    return polynomial


def _serialized(polynomial: Polynomial) -> list[dict[str, object]]:
    """Sparse coefficients, ordered by increasing power, with exact strings."""
    return [{"power": power, "coefficient": str(polynomial[power])}
            for power in sorted(polynomial)]


def _nonpalindrome(digits: list[int], initial: list[int],
                   growth: list[int]) -> dict[str, object]:
    # All lengths remain positive, so canonical RLE is unique for every m.
    if digits != digits[::-1]:
        return {"verified": True, "reason": "asymmetric_run_digits"}
    common_root = None
    equations = []
    for i in range(len(digits) // 2):
        constant = initial[i] - initial[-1 - i]
        slope = growth[i] - growth[-1 - i]
        equations.append({"constant": constant, "slope": slope})
        if slope == 0:
            if constant:
                return {"verified": True,
                        "reason": "unequal_mirror_lengths_for_every_parameter",
                        "mirror_length_equations": equations}
            continue
        root = Fraction(-constant, slope)
        if root < 0 or root.denominator != 1:
            return {"verified": True,
                    "reason": "mirror_length_root_outside_nonnegative_integers",
                    "excluded_root": str(root),
                    "mirror_length_equations": equations}
        if common_root is not None and root != common_root:
            return {"verified": True,
                    "reason": "inconsistent_mirror_length_roots",
                    "mirror_length_equations": equations}
        common_root = root
    if common_root is None:
        return {"verified": False, "reason": "palindrome_for_every_parameter",
                "palindromic_parameter": 0}
    return {"verified": False, "reason": "palindrome_at_nonnegative_integer_parameter",
            "palindromic_parameter": int(common_root),
            "mirror_length_equations": equations}


def verify_affine_family(base: int, phases: list[dict]) -> dict:
    """Verify closure and non-palindromicity for every integer m >= 0.

    Each phase must contain equally sized nonempty lists named
    ``digits_most_first``, ``initial_lengths``, and ``growth_per_cycle``.
    The optional ``phase`` field, if present, must equal its list index.
    Malformed inputs and failed proof obligations return ``not_verified``;
    they never promote a finite numerical match into a symbolic certificate.
    """
    report: dict[str, object] = {
        "status": "not_verified",
        "method": "exact_rational_polynomial_identity",
        "scope": "affine_family_only",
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
    fields = ("digits_most_first", "initial_lengths", "growth_per_cycle")
    for index, phase in enumerate(phases):
        if not isinstance(phase, dict):
            return failure("invalid_phase: expected a dictionary", failed_phase=index)
        if "phase" in phase and (not _integer(phase["phase"]) or phase["phase"] != index):
            return failure("invalid_phase_index", failed_phase=index)
        if any(not isinstance(phase.get(field), list) for field in fields):
            return failure("invalid_phase_fields: expected three lists", failed_phase=index)
        digits, initial, growth = (phase[field] for field in fields)
        if not digits or len(digits) != len(initial) or len(digits) != len(growth):
            return failure("invalid_run_lengths: lists must be nonempty and equally sized",
                           failed_phase=index)
        if any(not _integer(digit) or not 0 <= digit < base for digit in digits):
            return failure("invalid_run_digit", failed_phase=index)
        if digits[0] == 0:
            return failure("invalid_leading_zero", failed_phase=index)
        if any(left == right for left, right in zip(digits, digits[1:])):
            return failure("invalid_noncanonical_runs: neighboring digits must differ",
                           failed_phase=index)
        if any(not _integer(length) or length < 1 for length in initial):
            return failure("invalid_initial_length: expected positive integers",
                           failed_phase=index)
        if any(not _integer(delta) or delta < 0 for delta in growth):
            return failure("invalid_growth: expected nonnegative integers", failed_phase=index)
    if not any(any(phase["growth_per_cycle"]) for phase in phases):
        return failure("no_growing_run: an infinite growing family is required")

    polynomials = []
    reversals = []
    checks = report["phase_checks"]
    for index, phase in enumerate(phases):
        digits, initial, growth = (phase[field] for field in fields)
        nonpalindrome = _nonpalindrome(digits, initial, growth)
        check = {"phase": index, "nonpalindrome": nonpalindrome}
        checks.append(check)
        if not nonpalindrome["verified"]:
            return failure("phase_can_be_palindrome", failed_phase=index,
                           palindromic_parameter=nonpalindrome["palindromic_parameter"])
        polynomial = _word_polynomial(base, digits, initial, growth)
        reversal = _word_polynomial(base, digits, initial, growth, reverse=True)
        polynomials.append(polynomial)
        reversals.append(reversal)
        check["polynomial"] = _serialized(polynomial)
        check["reverse_polynomial"] = _serialized(reversal)

    for index, (polynomial, reversal) in enumerate(zip(polynomials, reversals)):
        if index + 1 < len(phases):
            successor = polynomials[index + 1]
        else:
            # m -> m+1 means q -> base*q, not q -> q+1.
            successor = {power: coefficient * base**power
                         for power, coefficient in polynomials[0].items()}
        difference = dict(polynomial)
        for power, coefficient in reversal.items():
            _add_term(difference, power, coefficient)
        for power, coefficient in successor.items():
            _add_term(difference, power, -coefficient)
        checks[index]["successor_polynomial"] = _serialized(successor)
        checks[index]["transition_difference"] = _serialized(difference)
        checks[index]["transition_verified"] = not difference
        if difference:
            return failure("reverse_add_polynomial_identity_failed", failed_phase=index)

    report["status"] = "verified_symbolic_family"
    report["reason"] = "All transitions are polynomial identities and all phases are nonpalindromic for every integer m >= 0."
    return report
