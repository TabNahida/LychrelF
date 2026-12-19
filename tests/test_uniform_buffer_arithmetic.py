"""Exact arithmetic controls for uniform-buffer residue obstructions."""

from pathlib import Path
import json
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))

from lychrelf.uniform_buffer_arithmetic import character_eligibility, insertion_classes, return_period_divisor
from validate_raw_plateau_completion import raw_image


class UniformBufferArithmeticTests(unittest.TestCase):
    def test_noninvertible_three_and_zero_centers(self):
        self.assertEqual(insertion_classes(4, 2, 1, 2, 3)["classes"], [])
        self.assertEqual([row["extra_digits"] for row in insertion_classes(4, 2, 0, 2, 3)["classes"]], [0, 1, 2])
        self.assertEqual(len(insertion_classes(1634, 55, 0, 0, 385)["classes"]), 1)

    def test_nonunit_character_obstruction_is_preserved(self):
        self.assertFalse(character_eligibility(1, 23))
        self.assertEqual(insertion_classes(1634, 7, 1, 23, 385)["classes"], [])
        for extra in (0, 1, 385):
            word = [1, 1542] + [23] * (4 + extra) + [0]
            self.assertEqual(sum(word[1:]) % 23, 1)
            following = raw_image(word, 1634)
            self.assertEqual(following[0], 1)
            self.assertFalse(character_eligibility(sum(following[1:]) % 1633, 92))

    def test_previous_witness_alignment_is_recovered(self):
        result = insertion_classes(1634, 55, 550, 390, 385)
        self.assertEqual(result["classes"][0]["extra_digits"], 1574)
        self.assertEqual(result["insertion_period"], 628705)
        self.assertEqual(len(result["classes"]), 385)

    def test_return_divisors_distinguish_seed_compatibility(self):
        for center, plain, matched in ((22, 628705, 628705), (23, 2485, 27335),
                                       (71, 253, 8855), (0, 1, 385), (1633, 1, 385)):
            self.assertEqual(return_period_divisor(center, matches_seed_residue=False), plain)
            self.assertEqual(return_period_divisor(center, matches_seed_residue=True), matched)

    def test_finite_history_scope_is_explicit(self):
        report = json.loads((ROOT/"results/uniform_buffer_arithmetic.json").read_text())
        control = report["forward_control"]
        self.assertEqual(control["known_history_at_final_state"], 128)
        self.assertFalse(control["final_stable_depth_three_counterexample_claimed"])
        self.assertFalse(control["phases"][-1]["stable_endpoints"])
        self.assertFalse(report["arbitrary_history_construction_claimed"])

    def test_incorrect_period_is_rejected(self):
        with self.assertRaises(ValueError):
            insertion_classes(4, 2, 0, 2, 1)


if __name__ == "__main__":
    unittest.main()
