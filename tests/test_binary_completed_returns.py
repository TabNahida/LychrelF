"""Controls for visible returns, core reinjection, and claim boundaries."""
import copy
import json
from pathlib import Path
import unittest
from lychrelf.binary_completed_returns import (
    completed_return, core_escape, prefix_transfer, reset_to_next_core,
)
from scripts.validate_binary_completed_returns import full_core, validate

ROOT = Path(__file__).resolve().parents[1]


class CompletedReturnTests(unittest.TestCase):
    def test_free_carry_is_retained_in_middle(self):
        row = completed_return(44, 11)
        self.assertEqual(row["status"], "completed")
        self.assertEqual(row["loops"], 1)
        self.assertEqual(row["prefix"]["trace"][17]["carry"], 0)
        self.assertTrue(row["nonpalindromic"])
        self.assertEqual((row["final_middle"], row["final_width"]), (8118000, 28))

    def test_same_length_visible_return_with_different_carries(self):
        row = completed_return(311, 11)
        self.assertEqual(row["loops"], 0)
        self.assertEqual(row["raw_steps"], 24)
        self.assertTrue(row["nonpalindromic"])
        self.assertEqual([row["prefix"]["trace"][i]["carry"] for i in (0, 1, 3, 5)], [1, 1, 1, 1])
        self.assertEqual((row["final_middle"], row["final_width"]), (905472, 27))

    def test_palindrome_compatibility_is_separate(self):
        row = completed_return(87, 9)
        self.assertEqual(row["status"], "completed")
        self.assertFalse(row["nonpalindromic"])
        self.assertEqual(row["prefix"]["palindrome_phases"], [])
        self.assertTrue(row["recovery"]["recovery_palindrome"])
        self.assertEqual(completed_return(0, 1)["prefix"]["palindrome_phases"], [1, 3, 7, 9])

    def test_padding_does_not_commute_with_reinjection(self):
        self.assertEqual(reset_to_next_core(255, 8, 0)["next_prefix"]["failure_index"], 2)
        self.assertEqual(reset_to_next_core(255, 8, 3)["next_prefix"]["failure_index"], 14)
        self.assertEqual(reset_to_next_core(255, 8, 2)["next_prefix"]["status"], "prefix_complete")

    def test_core_formula_and_empty_width(self):
        for ell in range(8):
            for x in range(1 << ell):
                self.assertEqual(core_escape(x, ell), full_core(x, ell))
        with self.assertRaises(ValueError):
            prefix_transfer(0, -1)

    def test_caps_and_mutated_claim(self):
        self.assertEqual(completed_return(44, 11, 0)["status"], "cap_incomplete")
        row = json.loads((ROOT / "results/binary_completed_returns_certificate.json").read_text())
        bad = copy.deepcopy(row)
        bad["controls"][2]["result"]["nonpalindromic"] = False
        with self.assertRaises(AssertionError):
            validate(bad)


if __name__ == "__main__":
    unittest.main()
