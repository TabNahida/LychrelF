"""Arithmetic, domain, and closure checks for exact coefficient orbits."""

from fractions import Fraction
import json
from pathlib import Path
import unittest

from lychrelf.coefficient_orbits import (
    _nonpalindrome,
    _scaled_return,
    explore_coefficient_orbit,
    reverse_coefficients,
)
from lychrelf.core import digits_from_int, int_from_digits, reverse_add


def coefficients(serialized):
    return tuple(Fraction(x) for x in serialized)


def evaluate(polynomial, q):
    a, middle, constant = coefficients(polynomial)
    value = a*q*q + middle*q + constant
    if value.denominator != 1:
        raise AssertionError("a certified value must be integral")
    return int(value)


def reversed_integer(n, base):
    value = 0
    for digit in digits_from_int(n, base):
        value = value*base + digit
    return value


class CoefficientOrbitTests(unittest.TestCase):
    def check_report_arithmetic(self, report):
        """Cross-check the stated common domain using the ordinary digit engine."""
        base = report["base"]
        for extra in (0, 2):
            q = base**(report["minimum_parameter"] + extra)
            original_q = q * base**report["parameter_origin_shift"]
            self.assertEqual(evaluate(report["phases"][0]["coefficients"], q),
                             evaluate(report["input_coefficients"], original_q))
            for phase in report["phases"]:
                value = evaluate(phase["coefficients"], q)
                reversal = evaluate(phase["reverse_coefficients"], q)
                self.assertGreater(value, 0)
                self.assertEqual(reversal, reversed_integer(value, base))
                step = reverse_add(digits_from_int(value, base), base)
                self.assertEqual(int_from_digits(step.result, base),
                                 evaluate(phase["successor_coefficients"], q))
                if phase["nonpalindrome"]["verified"]:
                    self.assertNotEqual(value, reversal)
                derivation = phase["derivation"]
                shift = phase["additional_shift_since_derivation"]
                scale = base**shift
                self.assertEqual(shift, report["parameter_origin_shift"]
                                 - derivation["parameter_origin_shift"])
                for before, after in (("input_coefficients", "coefficients"),
                                      ("reverse_coefficients", "reverse_coefficients")):
                    a, middle, constant = coefficients(derivation[before])
                    self.assertEqual(coefficients(phase[after]),
                                     (a*scale*scale, middle*scale, constant))
                self.assertGreater(q*scale, Fraction(derivation["strict_q_lower_bound"]))

    def test_integer_reversals_against_digit_arithmetic(self):
        for base in (2, 3, 6, 10, 12):
            for triple in ((2, -1, -1), (1, -1, 0), (7, 5, 3),
                           (3, -17, 11), (5, 0, -1), (2, 0, 0)):
                with self.subTest(base=base, triple=triple):
                    report = reverse_coefficients(base, triple)
                    for offset in (0, 1, 3):
                        q = base**(report["minimum_parameter"] + offset)
                        n = evaluate(report["normalized_coefficients"], q)
                        r = evaluate(report["reverse_coefficients"], q)
                        self.assertEqual(r, reversed_integer(n, base))

    def test_fractional_reversal_uses_the_full_numeral_width(self):
        report = reverse_coefficients(10, (1, 0, 12345))
        self.assertEqual(report["parameter_origin_shift"], 0)
        self.assertEqual(coefficients(report["reverse_coefficients"]),
                         (Fraction(54321, 10000), 0, 1))
        self.assertEqual(report["minimum_parameter"], 5)
        q = 10**5
        self.assertEqual(evaluate(report["reverse_coefficients"], q),
                         reversed_integer(q*q + 12345, 10))

    def test_nonprime_base_denominators_need_only_divide_a_base_power(self):
        report = reverse_coefficients(6, (Fraction(1, 8), Fraction(1, 18), 0))
        self.assertEqual(report["parameter_origin_shift"], 2)
        self.assertEqual(coefficients(report["normalized_coefficients"]), (162, 2, 0))
        q = 6**report["minimum_parameter"]
        self.assertEqual(evaluate(report["reverse_coefficients"], q),
                         reversed_integer(evaluate(report["normalized_coefficients"], q), 6))

    def test_zero_high_block_is_repaired_by_an_explicit_origin_shift(self):
        report = reverse_coefficients(10, (1, -1, 0))
        self.assertEqual(report["parameter_origin_shift"], 1)
        self.assertEqual(report["derivation"]["high_block"], 99)

    def test_power_of_two_families_recovered_without_templates(self):
        for exponent in range(1, 7):
            base = 2**exponent
            triple = ((base+1)*base**3, -(base+1)*base, 0)
            report = explore_coefficient_orbit(base, triple, min_k=2, max_steps=20)
            with self.subTest(base=base):
                self.assertEqual(report["status"], "verified_coefficient_family")
                self.assertEqual(report["period"], 2*exponent + 2)
                self.assertEqual(report["cycle"]["start_step"], 0)
                self.assertEqual(report["parameter_growth_per_cycle"], 1)
                self.assertFalse(report["specific_seed_verified"])
                self.assertFalse(report["seed_prefix_verified"])
                self.check_report_arithmetic(report)

    def test_published_nonpower_controls_recovered_and_all_coefficients_match(self):
        path = Path(__file__).resolve().parents[1] / "results" / "known_examples.json"
        data = json.loads(path.read_text())
        recovered = []
        for example in data["known_examples"]:
            base = example["base"]
            if base not in (11, 17, 26):
                continue
            checks = example["certificate"]["phase_checks"]

            def stored_triple(serialized):
                entries = {item["power"]: Fraction(item["coefficient"]) for item in serialized}
                return tuple(entries.get(power, Fraction(0)) for power in (2, 1, 0))

            report = explore_coefficient_orbit(base, stored_triple(checks[0]["polynomial"]),
                                               max_steps=8)
            with self.subTest(base=base):
                self.assertEqual(report["status"], "verified_coefficient_family")
                self.assertEqual(report["period"], len(checks))
                self.assertEqual(report["parameter_origin_shift"], 0)
                for phase, expected in zip(report["phases"], checks):
                    self.assertEqual(coefficients(phase["coefficients"]),
                                     stored_triple(expected["polynomial"]))
                    self.assertEqual(coefficients(phase["reverse_coefficients"]),
                                     stored_triple(expected["reverse_polynomial"]))
                self.check_report_arithmetic(report)
                recovered.append(base)
        self.assertEqual(recovered, [11, 17, 26])

    def test_origin_shift_preserves_all_old_phases_and_a_nontrivial_entry_path(self):
        report = explore_coefficient_orbit(2, (1, -5, 1), max_steps=12, min_k=12)
        self.assertEqual(report["status"], "verified_coefficient_family")
        self.assertEqual(report["cycle"], {"start_step": 7, "return_step": 11,
                                           "period": 4, "parameter_growth": 1})
        self.assertEqual(report["parameter_origin_shift"], 3)
        self.assertEqual(len(report["origin_shift_events"]), 2)
        self.assertGreaterEqual(report["minimum_original_parameter"], 12)
        self.check_report_arithmetic(report)

    def test_fractional_start_can_have_a_proved_scaled_return(self):
        report = explore_coefficient_orbit(4, (Fraction(5, 4), Fraction(-5, 4), 0),
                                           max_steps=8)
        self.assertEqual(report["status"], "verified_coefficient_family")
        self.assertEqual(report["parameter_origin_shift"], 1)
        self.assertEqual(report["period"], 6)
        self.check_report_arithmetic(report)
        self.assertEqual(json.loads(json.dumps(report)), report)

    def test_a_future_palindromic_phase_prevents_a_certificate(self):
        report = explore_coefficient_orbit(10, (1, 0, 12345), max_steps=6)
        self.assertEqual(report["status"], "identically_palindromic_phase")
        self.assertEqual(report["palindromic_phase"], 1)
        self.assertIsNone(report["cycle"])
        self.assertEqual(report["parameter_origin_shift"], 2)
        self.assertFalse(report["phases"][1]["nonpalindrome"]["verified"])
        self.check_report_arithmetic(report)

    def test_budget_exhaustion_never_certifies_a_finite_prefix(self):
        report = explore_coefficient_orbit(2, (24, -6, 0), max_steps=1)
        self.assertEqual(report["status"], "no_return_within_limit")
        self.assertIsNone(report["cycle"])
        self.assertNotIn("period", report)
        self.assertEqual(report["transitions_derived"], 1)

    def test_exact_return_requires_all_three_coefficients_and_even_leading_exponent(self):
        previous = tuple(map(Fraction, (3, 5, 7)))
        self.assertEqual(_scaled_return(previous, tuple(map(Fraction, (48, 20, 7))), 2), 2)
        for current in ((48, 21, 7), (48, 20, 8), (24, 10, 7), (3, 5, 7)):
            self.assertIsNone(_scaled_return(previous, tuple(map(Fraction, current)), 2))

    def test_safe_root_bound_excludes_a_real_palindrome_parameter(self):
        # The difference is (q-2)**2. q=2 must not be inside the proved domain.
        proof = _nonpalindrome(tuple(map(Fraction, (1, 0, 0))),
                               tuple(map(Fraction, (0, 4, -4))), 2)
        self.assertTrue(proof["verified"])
        self.assertGreater(2**proof["minimum_parameter"],
                           Fraction(proof["root_modulus_upper_bound"]))
        self.assertGreater(proof["minimum_parameter"], 1)
        self.assertEqual(evaluate(proof["difference_coefficients"], 2), 0)
        constant = _nonpalindrome(tuple(map(Fraction, (1, 2, 3))),
                                  tuple(map(Fraction, (1, 2, 2))), 10)
        self.assertEqual(constant["reason"], "nonzero_constant")
        self.assertEqual(constant["minimum_parameter"], 0)

    def test_invalid_inputs_are_rejected_before_search(self):
        for base in (True, 2.0, "2"):
            with self.assertRaises(TypeError):
                explore_coefficient_orbit(base, (1, 2, 3))
        for base in (-1, 0, 1):
            with self.assertRaises(ValueError):
                reverse_coefficients(base, (1, 2, 3))
        for triple in ((0, 1, 2), (-1, 1, 2), (1, 2, Fraction(1, 2)),
                       (Fraction(1, 3), 0, 0), (1, Fraction(1, 7), 0), (1, 2)):
            with self.assertRaises(ValueError):
                explore_coefficient_orbit(10, triple)
        for triple in ((1.0, 0, 0), (True, 0, 0)):
            with self.assertRaises(TypeError):
                reverse_coefficients(10, triple)
        for kwargs in ({"max_steps": 0}, {"min_k": -1}):
            with self.assertRaises(ValueError):
                explore_coefficient_orbit(2, (24, -6, 0), **kwargs)
        for kwargs in ({"max_steps": True}, {"min_k": 1.5}):
            with self.assertRaises(TypeError):
                explore_coefficient_orbit(2, (24, -6, 0), **kwargs)


if __name__ == "__main__":
    unittest.main()
