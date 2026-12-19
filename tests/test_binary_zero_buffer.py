"""Independent checks and corruption controls for the zero-buffer theorem."""

from copy import deepcopy
from fractions import Fraction
import unittest

from lychrelf.binary_zero_buffer import (
    buffered_integer, family_state, guaranteed_gap, radial_integer, radial_value,
    shadow_step,
)
from scripts.certify_binary_zero_buffer import build_payload
from scripts.validate_binary_zero_buffer import check_direct, check_symbolic, verify_payload


class ZeroBufferTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.payload = build_payload()

    def test_independent_certificate_audit(self):
        result = verify_payload(self.payload)
        self.assertEqual(result["coupling"]["both_carry_cases"], 21844)
        self.assertEqual(result["direct_integers"]["integer_cases"], 882)

    def test_symbolic_word_corruption_is_rejected(self):
        data = deepcopy(self.payload)
        data["symbolic_words"]["P"][1][2] -= 1
        with self.assertRaises(AssertionError):
            check_symbolic(data)

    def test_symbolic_coefficient_corruption_is_rejected(self):
        data = deepcopy(self.payload)
        data["word_polynomials_in_u"]["S"][0][1] += 1
        with self.assertRaises(AssertionError):
            check_symbolic(data)

    def test_integer_control_corruption_is_rejected(self):
        data = deepcopy(self.payload)
        data["direct_integer_controls"][0]["palindrome_steps"] = []
        with self.assertRaises(AssertionError):
            check_direct(data)

    def test_radial_round_trip_and_input_guards(self):
        for value in range(256):
            self.assertEqual(radial_integer(radial_value(value)), value)
        for call in (lambda: family_state(3), lambda: guaranteed_gap(15),
                     lambda: buffered_integer(16, 4, 2), lambda: radial_integer(Fraction(1, 3)),
                     lambda: shadow_step(6, 2), lambda: radial_value(-1)):
            with self.assertRaises(ValueError):
                call()


if __name__ == "__main__":
    unittest.main()
