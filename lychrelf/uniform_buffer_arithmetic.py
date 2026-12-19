"""Exact residue insertion classes and return-period obstructions for buffers."""

from math import gcd

from .raw_plateau_completion import completion_problem
from .raw_plateau_history import seed_residue


def insertion_classes(base, width, residue, center, period):
    """All nonnegative insertion lengths, represented modulo a proved period.

Unlike the earlier unit-center helper, this includes nonunit and zero
centers and bases with a noninvertible three modulo base-1.
    """
    if any(type(value) is not int for value in (base, width, residue, center, period)):
        raise ValueError("integer parameters are required")
    if base < 4 or base % 2 or width < 2 or not 0 <= center < base or period < 1:
        raise ValueError("invalid even-base buffer parameters")
    modulus = base - 1
    if pow(4, period, 3 * modulus) != 1:
        raise ValueError("the supplied period does not preserve the exact seed residue")
    common = gcd(period * center, modulus)
    quotient_modulus = modulus // common
    inverse = pow(period * center // common, -1, quotient_modulus) if quotient_modulus > 1 else 0
    rows = []
    for remainder in range(period):
        target = seed_residue(base, width + remainder)
        difference = target - residue - remainder * center
        if difference % common:
            continue
        quotient = (difference // common * inverse) % quotient_modulus if quotient_modulus > 1 else 0
        rows.append({"remainder": remainder, "quotient": quotient,
                     "extra_digits": remainder + period * quotient,
                     "matched_residue": target})
    return {"modulus": modulus, "seed_period": period, "gcd": common,
            "insertion_period": period * quotient_modulus,
            "classes": sorted(rows, key=lambda row: row["extra_digits"])}


def character_eligibility(residue, center):
    """Exact feasibility criterion for base 1634, at any initial width."""
    return all(center % prime != 0 or pow((3 * residue + 2) % prime, (prime - 1) // 2, prime) == 1
               for prime in (23, 71))


def return_period_divisor(center, *, matches_seed_residue):
    """Necessary divisor of a fixed-flank uniform-buffer return period.

A returned family has the same center digit and fixed flanks, with one
extra center digit per continuing raw map. No existence is asserted.
    """
    if type(center) is not int or not 0 <= center < 1634:
        raise ValueError("a base-1634 digit is required")
    reduced = 1633 // gcd(center, 1633)
    if matches_seed_residue:
        return 385 * reduced
    order = {1: 1, 23: 11, 71: 35, 1633: 385}[reduced]
    return order * reduced


def period_one_problem(outer, center):
    """The recorded bounded small-fringe probe; it imposes no seed residue."""
    if type(outer) is not int or outer < 1 or center not in (0, 1633):
        raise ValueError("positive flank width and endpoint bulk digit required")
    length = 7
    problem = completion_problem(1634, 1, 1 + 2 * outer + length,
                                 decision_depth=1, drive=1, timeout_ms=3000)
    rows, bits = problem["variables"], problem["bit_width"]
    assertions = [f"(assert (= {rows[0][i]} (_ bv{center} {bits})))" for i in range(outer, outer + length)]
    assertions += [f"(assert (= {rows[-1][i]} (_ bv{center} {bits})))" for i in range(outer, outer + length + 1)]
    for i in range(outer):
        assertions.extend((f"(assert (= {rows[0][i]} {rows[-1][i]}))",
                           f"(assert (= {rows[0][-1-i]} {rows[-1][-1-i]}))"))
    problem["smt2"] = problem["smt2"].replace("(check-sat)", "\n".join(assertions) + "\n(check-sat)")
    problem["buffer_period_constraint"] = {"outer": outer, "center_digit": center, "center_length": length, "period": 1}
    return problem
