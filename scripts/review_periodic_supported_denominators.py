"""Focused independent scalar audit of periodic denominator normalization.

Inputs are built by undoing a known origin shift on integral-valued
periodic polynomials. Scalar reversal audits both the recovered local
domain and all translated phases of four-step symbolic explorations.
"""

from fractions import Fraction as F
import json
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.periodic_polynomial_orbits import (
    explore_periodic_polynomial, reverse_periodic_polynomial,
)


def evaluate(coefficients, q):
    value = F(0)
    for coefficient in coefficients:
        value = value * q + F(coefficient)
    assert value.denominator == 1
    return value.numerator


def reverse(value, base):
    result = 0
    while value:
        value, digit = divmod(value, base)
        result = result * base + digit
    return result


def main():
    seed = 128620261019
    random = Random(seed)
    cases = normalization_checks = phase_checks = 0
    for base in (6, 10, 12):
        for width in (1, 2, 3):
            block_base = base**width
            for degree in (1, 2, 4):
                for undo_shift in (1, 3):
                    normalized = [F(1, block_base - 1)]
                    normalized += [F(random.randint(-3 * block_base, 3 * block_base),
                                     block_base - 1) for _ in range(degree - 1)]
                    normalized += [F(-random.randint(1, 8)) - sum(normalized)]
                    original = [v / F(block_base**(undo_shift * (degree - i)))
                                for i, v in enumerate(normalized)]
                    result = reverse_periodic_polynomial(base, original, word_width=width)
                    for k in range(result["minimum_parameter"], result["minimum_parameter"] + 3):
                        value = evaluate(original, block_base**(result["parameter_origin_shift"] + k))
                        assert value > 0
                        assert value == evaluate(result["normalized_coefficients"], block_base**k)
                        assert reverse(value, base) == evaluate(result["reverse_coefficients"], block_base**k)
                        normalization_checks += 1
                    orbit = explore_periodic_polynomial(base, original, word_width=width,
                                                        max_steps=4, min_k=undo_shift)
                    for k in (orbit["minimum_parameter"], orbit["minimum_parameter"] + 1):
                        value = evaluate(original, block_base**(orbit["parameter_origin_shift"] + k))
                        for phase in orbit["phases"]:
                            assert value == evaluate(phase["coefficients"], block_base**k)
                            reversed_value = reverse(value, base)
                            assert reversed_value == evaluate(phase["reverse_coefficients"], block_base**k)
                            value += reversed_value
                            assert value == evaluate(phase["successor_coefficients"], block_base**k)
                            phase_checks += 1
                    cases += 1
    report = {
        "status": "independent_supported_denominator_and_origin_review_passed",
        "script": "scripts/review_periodic_supported_denominators.py",
        "seed": seed, "bases": [6, 10, 12], "word_widths": [1, 2, 3],
        "degrees": [1, 2, 4], "input_inverse_origin_shifts": [1, 3],
        "cases": cases, "single_reversal_boundary_checks": normalization_checks,
        "common_domain_orbit_phase_checks": phase_checks,
        "scope": "Focused review of supported denominator normalization, rational carries, and translated common domains; no new search or infinite-cycle claim.",
    }
    (ROOT / "results/periodic_polynomial_supported_denominator_review.json").write_text(
        json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
