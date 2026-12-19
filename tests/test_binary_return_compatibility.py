"""Finite middle arithmetic, witness validation, and corruption controls."""

from copy import deepcopy
import unittest

from lychrelf.binary_return_compatibility import middle_step, true_buffer_depth
from scripts.certify_binary_return_compatibility import build_payload
from scripts.validate_binary_return_compatibility import audit_formula, verify_payload


class ReturnCompatibilityTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.payload = build_payload()

    def test_independent_actual_integer_audit(self):
        report = verify_payload(self.payload)
        self.assertEqual(report["minimum_middle_search"]["minimum_middle_width"], 14)
        self.assertEqual(report["actual_trajectory"]["complete_initial_normalized_segments"], 18)

    def test_producer_middle_formula_against_full_integer_addition(self):
        self.assertEqual(audit_formula(middle_step)["cases"], 21142)

    def test_actual_carry_corruption_is_rejected(self):
        payload = deepcopy(self.payload)
        payload["whole_return"]["trace"][-3]["actual"]["high_carry"] = 0
        with self.assertRaises(AssertionError):
            verify_payload(payload)

    def test_guards_and_disjoint_buffer_depth(self):
        for args in ((0, 0, 1, 0, 0), (3, 0, 3, 0, 0), (3, 0, 4, 2, 1)):
            with self.assertRaises(ValueError):
                middle_step(*args)
        empty_middle = 3*2**12+6
        self.assertEqual(true_buffer_depth(empty_middle)["common_depth"], 7)


if __name__ == "__main__":
    unittest.main()
