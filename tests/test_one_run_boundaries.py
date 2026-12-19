"""Independent arithmetic checks for exact one-run boundary dynamics."""

from fractions import Fraction
import json
from pathlib import Path
import random
import unittest

from lychrelf.core import digits_from_int, int_from_digits, is_palindrome, reverse_add
from lychrelf.one_run_boundaries import (
    canonical_one_run, explore_one_run_boundaries, one_run_bulk_constraints,
    reverse_one_run_coefficients,
)


def value(word, base):
    total = 0
    for digit in word:
        total = total * base + digit
    return total


def reverse_integer(number, base):
    total = 0
    while number:
        number, digit = divmod(number, base)
        total = total * base + digit
    return total


def evaluate(coefficients, base, parameter):
    a, c = map(Fraction, coefficients)
    result = a * base**parameter + c
    assert result.denominator == 1
    return int(result)


class OneRunBoundaryTests(unittest.TestCase):
    def test_exact_reversal_against_independent_digit_arithmetic(self):
        rng = random.Random(21779)
        cases = 0
        for base in (2, 3, 4, 6, 10, 12, 17, 36):
            for _ in range(120):
                digit = rng.randrange(base)
                prefix = [rng.randrange(1, base)] + [rng.randrange(base) for _ in range(rng.randrange(4))]
                suffix = [rng.randrange(base) for _ in range(rng.randrange(5))]
                alpha = Fraction(digit, base - 1)
                a = (value(prefix, base) + alpha) * base**len(suffix)
                c = value(suffix, base) - alpha * base**len(suffix)
                # Include supported base-power denominators and negative origins.
                shift = rng.randrange(-3, 4)
                a *= Fraction(base**(-shift)) if shift <= 0 else Fraction(1, base**shift)
                proof = reverse_one_run_coefficients(base, a, c)
                boundary = proof["boundary"]
                ar, cr = map(Fraction, proof["reverse_coefficients"])
                successor = canonical_one_run(base, a + ar, c + cr)
                self.assertEqual(successor["bulk_digit"] % (base - 1),
                                 2 * boundary["bulk_digit"] % (base - 1))
                minimum = max(proof["minimum_parameter"], shift + 1)
                for parameter in (minimum, minimum + 1, minimum + 7):
                    expected_word = prefix + [digit] * (parameter - shift) + suffix
                    number = value(expected_word, base)
                    self.assertEqual(number, a * base**parameter + c)
                    run = parameter + boundary["run_length"]["constant"]
                    canonical_word = (boundary["prefix_digits_most_first"]
                                      + [boundary["bulk_digit"]] * run
                                      + boundary["suffix_digits_most_first"])
                    self.assertEqual(canonical_word, list(digits_from_int(number, base))[::-1])
                    self.assertEqual(evaluate(proof["reverse_coefficients"], base, parameter),
                                     reverse_integer(number, base))
                    cases += 1
        self.assertEqual(cases, 2880)

    def test_empty_boundaries_extreme_digits_and_suffix_padding(self):
        zero_run = reverse_one_run_coefficients(10, 1, 0)
        self.assertEqual(zero_run["reverse_coefficients"], ["0", "1"])
        self.assertEqual(zero_run["boundary"]["suffix_digits_most_first"], [])
        max_run = reverse_one_run_coefficients(10, 1, -1)
        self.assertEqual(max_run["reverse_coefficients"], ["1", "-1"])
        self.assertEqual(max_run["boundary"]["prefix_digits_most_first"], [])
        self.assertEqual(max_run["boundary"]["bulk_digit"], 9)
        padded = canonical_one_run(4, "67055005110108160/3", "-2481280/3")
        self.assertEqual(padded["suffix_digits_most_first"], [0, 2, 0, 2, 3, 1, 2, 2, 0, 0, 0])
        self.assertEqual(padded["boundary_origin_exponent"], -17)
        self.assertEqual(padded["minimum_parameter"], 0)
        composite = canonical_one_run(6, Fraction(1, 8), 0)
        self.assertEqual(composite["boundary_origin_exponent"], 3)
        self.assertEqual(composite["minimum_parameter"], 4)

    def test_known_base_four_cycle_matches_independent_stored_certificate(self):
        path = Path(__file__).resolve().parents[1] / "results/known_examples.json"
        reference = next(row for row in json.loads(path.read_text())["known_examples"] if row["base"] == 4)
        report = explore_one_run_boundaries(4, "4197395034275840/3", "6545860/3", max_steps=6)
        self.assertEqual(report["status"], "verified_one_run_boundary_family")
        self.assertEqual(report["minimum_parameter"], 0)
        self.assertEqual(report["cycle"]["start_step"], 0)
        self.assertEqual(report["cycle"]["period"], 6)
        self.assertEqual(report["cycle"]["parameter_growth"], 3)
        self.assertFalse(report["parameter_origin_changed"])
        self.assertFalse(report["specific_seed_verified"])
        self.assertEqual(sum(x["boundary_transition"]["overflow"] for x in report["phase_checks"]), 3)
        for check, stored in zip(report["phase_checks"], reference["certificate"]["phase_checks"]):
            for key, field in (("coefficients", "polynomial"),
                               ("reverse_coefficients", "reverse_polynomial"),
                               ("successor_coefficients", "successor_polynomial")):
                terms = {term["power"]: term["coefficient"] for term in stored[field]}
                self.assertEqual(check[key], [terms[3], terms[0]])
        for parameter in (0, 1, 2, 7, 19):
            number = evaluate(report["input_coefficients"], 4, parameter)
            for check in report["phase_checks"]:
                self.assertEqual(number, evaluate(check["coefficients"], 4, parameter))
                digits = digits_from_int(number, 4)
                self.assertFalse(is_palindrome(digits))
                number = int_from_digits(reverse_add(digits, 4).result, 4)
            self.assertEqual(number, evaluate(report["input_coefficients"], 4, parameter + 3))
        self.assertEqual(json.loads(json.dumps(report)), report)

    def test_autonomous_boundary_transition_is_independent_of_scale(self):
        a, c = Fraction(4197395034275840, 3), Fraction(6545860, 3)
        first = explore_one_run_boundaries(4, a, c, max_steps=6)
        scaled = explore_one_run_boundaries(4, a * 4**5, c, max_steps=6)
        self.assertEqual(first["cycle"]["same_boundary_state"], scaled["cycle"]["same_boundary_state"])
        for left, right in zip(first["phase_checks"], scaled["phase_checks"]):
            self.assertEqual(left["boundary_transition"], right["boundary_transition"])
            self.assertEqual(left["derivation"]["boundary"]["boundary_origin_exponent"] - 5,
                             right["derivation"]["boundary"]["boundary_origin_exponent"])

    def test_finite_palindrome_parameter_is_excluded_on_one_common_domain(self):
        # 1 2^k 121 in base three is palindromic at k=1, but not identically.
        report = explore_one_run_boundaries(3, 54, -11, max_steps=1)
        self.assertEqual(report["status"], "no_boundary_return_within_limit")
        self.assertEqual(report["phase_checks"][0]["nonpalindrome"]["minimum_parameter"], 2)
        self.assertEqual(report["minimum_parameter"], 3)  # The terminal boundary has a stronger domain.
        self.assertEqual(report["phase_checks"][0]["nonpalindrome"]["excluded_parameter"], 1)
        for k in (1, 2, 4):
            self.assertEqual(is_palindrome(digits_from_int(54 * 3**k - 11, 3)), k == 1)
        self.assertIsNone(report["cycle"])

    def test_identical_palindrome_and_step_limit_do_not_claim_a_family(self):
        report = explore_one_run_boundaries(10, 1, -1)
        self.assertEqual(report["status"], "identically_palindromic_phase")
        self.assertFalse(report["phase_checks"][0]["nonpalindrome"]["verified"])
        self.assertIsNone(report["cycle"])
        limited = explore_one_run_boundaries(4, "4197395034275840/3", "6545860/3", max_steps=5)
        self.assertEqual(limited["status"], "no_boundary_return_within_limit")
        self.assertIsNone(limited["cycle"])
        self.assertEqual(limited["transitions_derived"], 5)
        terminal = explore_one_run_boundaries(10, 1, 0, max_steps=1)
        self.assertEqual(terminal["final_inspected_boundary"]["minimum_parameter"], 2)
        self.assertEqual(terminal["minimum_parameter"], 2)
        self.assertEqual(terminal["final_inspected_coefficients"], ["1", "1"])

    def test_absorbing_extremes_have_strictly_monotone_constants(self):
        for base in (2, 3, 4, 6, 10, 17):
            for a0 in (1, 2, base, base**2 + 1):
                for c0 in (-base**2, -1, 0, base**2):
                    a, c = Fraction(a0), Fraction(c0)
                    expected_digit = 0 if c >= 0 else base - 1
                    for _ in range(8):
                        proof = reverse_one_run_coefficients(base, a, c)
                        self.assertEqual(proof["boundary"]["bulk_digit"], expected_digit)
                        ar, cr = map(Fraction, proof["reverse_coefficients"])
                        self.assertGreater(cr, 0) if c0 >= 0 else self.assertLess(cr, 0)
                        a, c = a + ar, c + cr

    def test_bulk_periods_transients_and_whole_base_obstruction(self):
        for base in range(2, 51):
            for digit in range(base):
                constraint = one_run_bulk_constraints(base, digit)
                forbidden = constraint["all_growing_one_run_boundary_cycles_excluded"]
                self.assertEqual(forbidden, ((base - 1) & (base - 2)) == 0)
                if forbidden:
                    self.assertFalse(constraint["can_be_on_boundary_cycle"])
                if constraint["can_be_on_boundary_cycle"]:
                    period = constraint["boundary_period_must_be_multiple_of"]
                    residues = [pow(2, j, base - 1) * digit % (base - 1) for j in range(period + 1)]
                    self.assertEqual(residues[0], residues[-1])
                    self.assertNotIn(digit, residues[1:-1])
                    self.assertNotIn(0, residues)
        self.assertEqual(one_run_bulk_constraints(13, 1)["transient_doublings"], 2)
        self.assertEqual(one_run_bulk_constraints(13, 1)["eventual_minimum_bulk_period"], 2)
        self.assertEqual(one_run_bulk_constraints(10, 1)["boundary_period_must_be_multiple_of"], 6)

    def test_invalid_coefficients_and_parameters_are_rejected(self):
        for base, a, c in ((1, 1, 0), (10, 0, 0), (10, -1, 0),
                           (10, Fraction(1, 7), 0), (6, Fraction(1, 14), 0),
                           (10, 1, Fraction(1, 2)), (4, Fraction(1, 3), 0)):
            with self.subTest(base=base, a=a, c=c), self.assertRaises(ValueError):
                canonical_one_run(base, a, c)
        for base, a, c in ((True, 1, 0), (4, 1.0, 0), (4, True, 0), (4, 1, 0.0)):
            with self.assertRaises(TypeError):
                canonical_one_run(base, a, c)
        for kwargs in ({"max_steps": 0}, {"min_k": -1}):
            with self.assertRaises(ValueError):
                explore_one_run_boundaries(4, 1, 0, **kwargs)


if __name__ == "__main__":
    unittest.main()
