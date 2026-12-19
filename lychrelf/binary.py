"""Reproduce the known four-phase binary Lychrel construction through 22.

The identities valid for every k >= 2 are proved in the project README.
``verify_binary_family`` checks finitely many instances for regressions; its
result is deliberately not presented as a proof of an infinite orbit.

Sources:
    https://oeis.org/A058042/a058042.txt
    https://radcliffe.dev/pdf/binary-reverse-add-22.pdf
"""

from .core import digits_from_int, int_from_digits, is_palindrome, reverse_add


Digits = tuple[int, ...]
Family = tuple[Digits, Digits, Digits, Digits]


def _check_parameter(value: int, name: str) -> None:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} must be an integer")
    if value < 2:
        raise ValueError(f"{name} must be at least 2")


def family(k: int) -> Family:
    """Return (A_k, B_k, C_k, D_k) as least-significant-digit-first tuples.

    With q = 2**k, these are the binary expansions of
    12*q*q - 3*q, 12*q*q + 9*q - 3, 24*q*q - 6*q, and
    24*q*q + 6*q - 3. Their digit words, with juxtaposition meaning
    concatenation and powers meaning repetition, are displayed highest
    digit first below; the returned tuples follow the core's opposite,
    least-significant-first storage convention::

        A_k = 10 1^k 01 0^k
        B_k = 11 0^(k-2) 1 000 1^(k-2) 01
        C_k = 10 1^k 01 0^(k+1)
        D_k = 11 0^k 1 0 1^(k-1) 01

    The parameter k must be an integer at least 2. A repetition of length
    zero is the empty word. This is a known construction, not a new result.
    """
    _check_parameter(k, "k")
    q = 1 << k
    return (
        digits_from_int(12 * q * q - 3 * q, 2),
        digits_from_int(12 * q * q + 9 * q - 3, 2),
        digits_from_int(24 * q * q - 6 * q, 2),
        digits_from_int(24 * q * q + 6 * q - 3, 2),
    )


def _word_family(k: int) -> tuple[Digits, ...]:
    """Build the documented words independently of the integer formulas."""
    words = (
        "10" + "1" * k + "01" + "0" * k,
        "11" + "0" * (k - 2) + "1" + "000" + "1" * (k - 2) + "01",
        "10" + "1" * k + "01" + "0" * (k + 1),
        "11" + "0" * k + "1" + "0" + "1" * (k - 1) + "01",
    )
    return tuple(tuple(int(digit) for digit in reversed(word)) for word in words)


def verify_binary_family(max_k: int) -> dict[str, object]:
    """Run finite regression checks for 2 <= k <= max_k, inclusively.

    Check the finite entry path from 22, the documented word shapes,
    non-palindromicity, all four transitions, and the reversal formulas.
    Return a JSON-compatible report with status ``finite_checks_passed``
    or ``finite_checks_failed``. Invalid parameters raise an exception.
    A successful report is a finite check, not a proof for all k.
    """
    _check_parameter(max_k, "max_k")
    prefix = (22, 35, 84, 105, 180)
    report: dict[str, object] = {
        "status": "finite_checks_passed",
        "base": 2,
        "min_k": 2,
        "max_k": max_k,
        "families_checked": 0,
        "family_transitions_checked": 0,
        "seed": 22,
        "seed_prefix": list(prefix),
        "seed_transitions_checked": 0,
        "is_proof": False,
        "note": "Finite regression checks of a known construction; the README gives the proof for every k >= 2.",
        "source": "https://radcliffe.dev/pdf/binary-reverse-add-22.pdf",
    }

    def failure(check: str, **details: object) -> dict[str, object]:
        report["status"] = "finite_checks_failed"
        report["failure"] = {"check": check, **details}
        return report

    for index, number in enumerate(prefix):
        digits = digits_from_int(number, 2)
        if is_palindrome(digits):
            return failure("seed_prefix_nonpalindrome", index=index, number=number)
        if index + 1 < len(prefix):
            expected = digits_from_int(prefix[index + 1], 2)
            actual = reverse_add(digits, 2).result
            if actual != expected:
                return failure("seed_prefix_transition", index=index)
            report["seed_transitions_checked"] = index + 1

    if digits_from_int(prefix[-1], 2) != family(2)[0]:
        return failure("seed_enters_family")

    for k in range(2, max_k + 1):
        states = family(k)
        if states != _word_family(k):
            return failure("word_shape", k=k)
        q = 1 << k
        reversals = (
            12 * q - 3,
            12 * q * q - 15 * q + 3,
            12 * q - 3,
            24 * q * q - 12 * q + 3,
        )
        successors = states[1:] + (family(k + 1)[0],)
        for phase, digits, expected_reverse, successor in zip(
            "ABCD", states, reversals, successors
        ):
            if is_palindrome(digits):
                return failure("family_nonpalindrome", k=k, phase=phase)
            # Leading zeros of the displayed reversed word occur at the
            # end of this least-significant-first tuple. Remove them.
            reverse_digits = list(reversed(digits))
            while len(reverse_digits) > 1 and reverse_digits[-1] == 0:
                reverse_digits.pop()
            if int_from_digits(reverse_digits, 2) != expected_reverse:
                return failure("reversal_formula", k=k, phase=phase)
            actual = reverse_add(digits, 2).result
            if actual != successor:
                return failure("family_transition", k=k, phase=phase)
            report["family_transitions_checked"] = (
                4 * (k - 2) + "ABCD".index(phase) + 1
            )
        report["families_checked"] = k - 1
    return report
