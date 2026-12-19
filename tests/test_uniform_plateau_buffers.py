"""Arithmetic controls for seed-residue-compatible constant-center inflation."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))

from lychrelf.raw_plateau_history import candidate_ancestor_digit
from lychrelf.uniform_plateau_buffers import alignment_classes, bulk_digit, center_records, inflate_records
from validate_raw_plateau_completion import raw_image, validate_witness


class UniformPlateauBufferTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads((ROOT/"results/uniform_plateau_buffers.json").read_text())

    def test_bulk_digit_by_integer_raw_arithmetic(self):
        for base in (4, 6, 14):
            for digit in range(base):
                word = [1, 0] + [digit] * 9 + [0]
                following = raw_image(word, base)[1:]
                self.assertEqual(following[3:-3], [bulk_digit(base, digit)] * 6)

    def test_insertion_preserves_both_parities(self):
        rows = self.report["protected_center_records"]
        for extra in (0, 1, 2, 5):
            chain = inflate_records(rows, extra)
            for before, after in zip(chain, chain[1:]):
                self.assertEqual(raw_image(before, 1634), after)

    def test_matched_residue_does_not_imply_seed_reachability(self):
        witness = self.report["first_residue_matched_witness"]
        checked = validate_witness(witness)
        self.assertEqual((checked["first_decisive_inner_depth"], checked["drive"]), (3, 1))
        self.assertEqual(candidate_ancestor_digit(witness["chain_least_first"][-1], 1634), 0)
        actual = self.report["saved_seed_comparison"]
        self.assertNotEqual((actual["a"], actual["e"]), (1630, 1))

    def test_corrupt_small_chain_is_rejected(self):
        chain = deepcopy(self.report["small_witness"]["chain_least_first"])
        chain[5][1] ^= 1
        with self.assertRaises(ValueError):
            center_records(chain, 1634, 3, 37)

    def test_alignment_minimum_and_invalid_inputs(self):
        rows = alignment_classes(1634, 55, 550, 390, 385)
        self.assertEqual(rows[0]["extra_digits"], 1574)
        self.assertEqual(rows, self.report["residue_alignment"]["classes"])
        with self.assertRaises(ValueError):
            alignment_classes(1634, 55, 550, 23, 385)
        with self.assertRaises(ValueError):
            bulk_digit(5, 1)
        with self.assertRaises(ValueError):
            inflate_records([], -1)


if __name__ == "__main__":
    unittest.main()
