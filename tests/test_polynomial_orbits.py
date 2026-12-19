"""Independent digit checks of arbitrary-degree reversal and cycle domains."""

from fractions import Fraction
import json
from pathlib import Path
import random
import unittest

from lychrelf.coefficient_orbits import explore_coefficient_orbit, reverse_coefficients
from lychrelf.polynomial_orbits import (
    constant_drift_obstruction, explore_polynomial_orbit, reverse_polynomial,
)


def evaluate(values, q):
    result = Fraction(0)
    for value in values:
        result = result*q + Fraction(value)
    if result.denominator != 1:
        raise AssertionError("family values must be integral on the stated domain")
    return int(result)


def reversal(value, base):
    result = 0
    while value:
        value, digit = divmod(value, base)
        result = result*base + digit
    return result


class PolynomialOrbitTests(unittest.TestCase):
    def test_constant_drift_classifies_highest_lower_sign_and_constant(self):
        cases = [
            # The sign is read from the highest nonzero lower coefficient;
            # later coefficients of the opposite sign do not override it.
            ((7, 0, 3, -500, 0), "strictly_increasing", 2, "3"),
            ((7, 0, -3, 500, -2), "strictly_decreasing", 2, "-3"),
            ((7, 0, -3, 500, 0), None, 2, "-3"),
            ((7, 0, 3, -500, -2), None, 2, "3"),
            ((7, 0, 0, 0), "strictly_increasing", None, None),
            ((7, 0, 0, 2), "strictly_increasing", 0, "2"),
            ((7, 0, 0, -2), "strictly_decreasing", 0, "-2"),
            ((1, -1), "strictly_decreasing", 0, "-1"),
        ]
        for values, direction, power, coefficient in cases:
            with self.subTest(values=values):
                result = constant_drift_obstruction(10, values)
                self.assertEqual(result["constant_direction"], direction)
                self.assertEqual(result["status"], "verified_constant_drift_obstruction"
                                 if direction else "not_excluded")
                self.assertEqual(result["leading_lower_power"], power)
                self.assertEqual(result["leading_lower_coefficient"], coefficient)
                self.assertEqual(result["constant_coefficient"], str(values[-1]))
                self.assertEqual(result["parameter_rescaling_preserves_obstruction"], direction is not None)

    def test_constant_drift_survives_rational_normalization_and_actual_successors(self):
        cases = [
            (6, (Fraction(1, 8), 0, Fraction(1, 9), -5, 0), "strictly_increasing"),
            (6, (Fraction(1, 8), 0, Fraction(-1, 9), 5, -2), "strictly_decreasing"),
            (10, (Fraction(1, 100), 0, -1), "strictly_decreasing"),
            (3, (1, 0, 0), "strictly_increasing"),
        ]
        for base, initial, direction in cases:
            current = tuple(map(Fraction, initial))
            for step in range(6):
                with self.subTest(base=base, initial=initial, step=step):
                    classified = constant_drift_obstruction(base, current)
                    self.assertEqual(classified["constant_direction"], direction)
                    proof = reverse_polynomial(base, current)
                    normalized = tuple(map(Fraction, proof["normalized_coefficients"]))
                    reverse = tuple(map(Fraction, proof["reverse_coefficients"]))
                    self.assertEqual(constant_drift_obstruction(base, normalized)["constant_direction"], direction)
                    self.assertEqual(normalized[-1], current[-1])
                    # Check the claimed step with the independent integer oracle,
                    # including cases where normalization changes the origin.
                    q = base**proof["minimum_parameter"]
                    numeric = evaluate(normalized, q)
                    self.assertEqual(reversal(numeric, base), evaluate(reverse, q))
                    successor = tuple(a+b for a, b in zip(normalized, reverse))
                    delta = successor[-1] - normalized[-1]
                    self.assertGreater(delta, 0) if direction == "strictly_increasing" else self.assertLess(delta, 0)
                    current = successor

    def test_constant_drift_does_not_exclude_a_known_scaled_return(self):
        # The binary four-step family has opposite signs in the criterion.
        initial = (24, -6, 0)
        result = constant_drift_obstruction(2, initial)
        self.assertEqual(result["status"], "not_excluded")
        self.assertIsNone(result["constant_direction"])
        orbit = explore_polynomial_orbit(2, initial, max_steps=4)
        self.assertEqual(orbit["status"], "verified_polynomial_family")
        for phase in orbit["phases"]:
            self.assertEqual(constant_drift_obstruction(2, phase["coefficients"])["status"], "not_excluded")

    def test_constant_drift_rejects_unsupported_domains_before_classification(self):
        for base, values in ((10, (Fraction(1, 3), 0)), (6, (Fraction(1, 5), -1)),
                             (6, (1, Fraction(1, 2))), (2, (0, 1)), (1, (1, 0))):
            with self.subTest(base=base, values=values), self.assertRaises(ValueError):
                constant_drift_obstruction(base, values)
        for base, values in ((True, (1, 0)), (2, (1.0, 0)), (2, (1, True))):
            with self.assertRaises(TypeError):
                constant_drift_obstruction(base, values)

    def test_random_signed_and_fractional_reversals_at_domain_boundary(self):
        rng = random.Random(20261019)
        for _ in range(180):
            base = rng.choice((2, 3, 4, 6, 10, 14, 26, 36))
            degree = rng.randrange(1, 8)
            values = [Fraction(rng.randrange(1, 40), base**rng.randrange(4))]
            values += [Fraction(rng.randrange(-90, 91), base**rng.randrange(4))
                       for _ in range(degree-1)]
            values += [Fraction(rng.randrange(-90, 91))]
            report = reverse_polynomial(base, values)
            for extra in (0, 1, 3):
                q = base**(report["minimum_parameter"]+extra)
                n = evaluate(report["normalized_coefficients"], q)
                self.assertGreater(n, 0)
                self.assertEqual(n, evaluate(values, q*base**report["parameter_origin_shift"]))
                self.assertEqual(reversal(n, base), evaluate(report["reverse_coefficients"], q))

    def test_quadratic_reversal_matches_existing_implementation(self):
        for base in (2, 6, 10, 26):
            for values in ((1, -5, 1), (2, 0, -1), (7, -101, -32),
                           (Fraction(1, base), Fraction(-3, base**2), 0)):
                old = reverse_coefficients(base, values)
                new = reverse_polynomial(base, values)
                for key in ("normalized_coefficients", "reverse_coefficients",
                            "parameter_origin_shift", "minimum_original_parameter"):
                    self.assertEqual(old[key], new[key])

    def test_quadratic_paths_match_existing_common_origins(self):
        for base, values in ((2, (1, -5, 1)), (4, (320, -20, 0)), (10, (1, 0, 12345))):
            old = explore_coefficient_orbit(base, values, max_steps=12)
            new = explore_polynomial_orbit(base, values, max_steps=12)
            for key in ("cycle", "parameter_origin_shift", "minimum_original_parameter",
                        "final_coefficients", "palindromic_phase"):
                self.assertEqual(old[key], new[key])
            for p, q in zip(old["phases"], new["phases"]):
                self.assertEqual(p["coefficients"], q["coefficients"])
                self.assertEqual(p["reverse_coefficients"], q["reverse_coefficients"])
                self.assertEqual(p["minimum_parameter"], q["minimum_parameter"])

    def test_higher_degree_resamplings_require_multiple_whole_cycles(self):
        # P(q^s) is an existing binary family sampled every s parameters.
        for stride in (2, 3):
            values = [24] + [0]*(2*stride)
            values[stride] = -6
            report = explore_polynomial_orbit(2, values, max_steps=4*stride)
            self.assertEqual(report["status"], "verified_polynomial_family")
            self.assertEqual(report["period"], 4*stride)
            self.assertEqual(report["parameter_growth_per_cycle"], 1)
            for extra in (0, 2):
                q = 2**(report["minimum_parameter"]+extra)
                current = evaluate(report["phases"][0]["coefficients"], q)
                for phase in report["phases"]:
                    self.assertEqual(current, evaluate(phase["coefficients"], q))
                    rev = reversal(current, 2)
                    self.assertNotEqual(current, rev)
                    current += rev
                    self.assertEqual(current, evaluate(phase["successor_coefficients"], q))
                self.assertEqual(current, evaluate(report["phases"][0]["coefficients"], 2*q))

    def test_linear_palindrome_is_not_certified(self):
        report = explore_polynomial_orbit(10, (1, 1))
        self.assertEqual(report["status"], "identically_palindromic_phase")
        self.assertIsNone(report["cycle"])

    def test_positive_degree_and_supported_denominators_required(self):
        for values in ((1,), (0, 1), (-1, 0), (1, Fraction(1, 2)), (Fraction(1, 3), 0)):
            with self.assertRaises(ValueError):
                reverse_polynomial(10, values)
        for values in ((1.0, 0), (1, True)):
            with self.assertRaises(TypeError):
                reverse_polynomial(2, values)

    def test_nonclosing_exact_prefix_is_not_a_family(self):
        report = explore_polynomial_orbit(10, (3, -5, 0, 7, -1), max_steps=1)
        self.assertEqual(report["status"], "no_return_within_limit")
        self.assertIsNone(report["cycle"])
        self.assertFalse(report["specific_seed_verified"])

    def test_all_saved_multifront_families_have_exact_edges_and_root_exclusions(self):
        data = json.loads((Path(__file__).resolve().parents[1]
                           / "results/multifront_polynomial_probe.json").read_text())
        checked = 0
        for row in data["rows"]:
            for hit in row["certificates"]:
                report = hit["report"]
                base = row["base"]
                for extra in (0, 1):
                    q = base**(report["minimum_parameter"]+extra)
                    current = evaluate(report["input_coefficients"],
                                       q*base**report["parameter_origin_shift"])
                    for phase in report["phases"]:
                        self.assertEqual(current, evaluate(phase["coefficients"], q))
                        rev = reversal(current, base)
                        self.assertEqual(rev, evaluate(phase["reverse_coefficients"], q))
                        self.assertNotEqual(current, rev)
                        current += rev
                        self.assertEqual(current, evaluate(phase["successor_coefficients"], q))
                    cycle = report["cycle"]
                    for _ in range(cycle["period"]):
                        self.assertNotEqual(current, reversal(current, base))
                        current += reversal(current, base)
                    start = report["phases"][cycle["start_step"]]
                    self.assertEqual(current, evaluate(start["coefficients"],
                                                       q*base**(2*cycle["parameter_growth"])))
                for phase in report["phases"]:
                    exclusion = phase["nonpalindrome"]
                    diff = list(map(Fraction, exclusion["difference_coefficients"]))
                    while not diff[0]:
                        diff.pop(0)
                    boundary = base**exclusion["minimum_parameter"]
                    # Independent positive-domain exclusion by strict dominance.
                    degree = len(diff)-1
                    self.assertGreater(abs(diff[0])*boundary**degree,
                                       sum(abs(c)*boundary**(degree-i)
                                           for i, c in enumerate(diff[1:], 1)))
                checked += 1
        self.assertEqual(checked, 6)


if __name__ == "__main__":
    unittest.main()
