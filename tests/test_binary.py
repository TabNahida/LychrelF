"""Regression tests for the published binary construction through 22."""

from types import SimpleNamespace
import unittest
from unittest.mock import patch

from lychrelf.binary import family, verify_binary_family
from lychrelf.core import digits_from_int, int_from_digits, is_palindrome, reverse_add


class BinaryFamilyTests(unittest.TestCase):
    def test_first_quartet_and_entry_path(self):
        self.assertEqual(
            family(2),
            tuple(tuple(map(int, reversed(word))) for word in (
                "10110100", "11100001", "101101000", "110010101"
            )),
        )
        digits = digits_from_int(22, 2)
        for expected in (35, 84, 105, 180):
            self.assertFalse(is_palindrome(digits))
            digits = reverse_add(digits, 2).result
            self.assertEqual(int_from_digits(digits, 2), expected)
        self.assertEqual(tuple(digits), family(2)[0])

    def test_four_phases_close_at_next_parameter(self):
        # Includes parameters well beyond fixed-width integer sizes.
        for k in (2, 3, 4, 31, 64, 127):
            with self.subTest(k=k):
                states = family(k)
                successors = states[1:] + (family(k + 1)[0],)
                for digits, successor in zip(states, successors):
                    self.assertIsInstance(digits, tuple)
                    self.assertFalse(is_palindrome(digits))
                    self.assertEqual(
                        reverse_add(digits, 2).result, successor
                    )

    def test_finite_report_is_explicitly_not_a_proof(self):
        for max_k in (2, 100):
            with self.subTest(max_k=max_k):
                report = verify_binary_family(max_k)
                self.assertEqual(report["status"], "finite_checks_passed")
                self.assertIs(report["is_proof"], False)
                self.assertEqual(report["families_checked"], max_k - 1)
                self.assertEqual(report["family_transitions_checked"], 4 * (max_k - 1))
                self.assertEqual(report["seed_transitions_checked"], 4)

    def test_bad_transition_produces_failure_report(self):
        with patch("lychrelf.binary.reverse_add", return_value=SimpleNamespace(result=(1,))):
            report = verify_binary_family(2)
        self.assertEqual(report["status"], "finite_checks_failed")
        self.assertEqual(report["failure"]["check"], "seed_prefix_transition")
        self.assertEqual(report["seed_transitions_checked"], 0)
        self.assertIs(report["is_proof"], False)

    def test_later_family_transition_produces_failure_report(self):
        bad_input = family(3)[1]

        def broken_step(digits, base):
            if tuple(digits) == bad_input:
                return SimpleNamespace(result=(1,))
            return reverse_add(digits, base)

        with patch("lychrelf.binary.reverse_add", side_effect=broken_step):
            report = verify_binary_family(3)
        self.assertEqual(report["status"], "finite_checks_failed")
        self.assertEqual(report["failure"], {"check": "family_transition", "k": 3, "phase": "B"})
        self.assertEqual(report["families_checked"], 1)
        self.assertEqual(report["family_transitions_checked"], 5)

    def test_invalid_parameters(self):
        for function in (family, verify_binary_family):
            for value in (-1, 0, 1):
                with self.subTest(function=function.__name__, value=value):
                    with self.assertRaises(ValueError):
                        function(value)
            for value in (True, False, 2.0, "2", None):
                with self.subTest(function=function.__name__, value=value):
                    with self.assertRaises(TypeError):
                        function(value)


if __name__ == "__main__":
    unittest.main()
