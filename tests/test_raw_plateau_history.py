"""Controls for exact seed selection and the stronger-history witness."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))

from lychrelf.raw_plateau_history import candidate_ancestor_digit, seed_constrained_problem, seed_residue
from validate_raw_plateau_completion import raw_image, validate_witness
from validate_raw_plateau_history import audit_frontier


class RawPlateauHistoryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads((ROOT/"results/raw_plateau_history.json").read_text())

    def test_selector_without_an_inverse_of_three(self):
        for base in (4, 6, 10, 14, 1634):
            residue = 0
            for width in range(2, 42):
                self.assertEqual(seed_residue(base, width), residue)
                residue = (4*residue+2) % (base-1)

    def test_all_small_two_digit_ancestors_are_distinguished(self):
        for base in (4, 6, 14):
            for ancestor in range(base//2):
                word = [1, ancestor]
                for _ in range(12):
                    word = raw_image(word, base)
                    if word[0] != 1:
                        break
                    self.assertEqual(candidate_ancestor_digit(word, base), ancestor)
                    self.assertEqual(sum(word[1:]) % (base-1) == seed_residue(base, len(word)), ancestor == 0)

    def test_twelve_predecessor_witness_by_scalar_arithmetic(self):
        row = validate_witness(self.report["P12_witness"])
        self.assertEqual((row["raw_maps_verified"], row["first_decisive_inner_depth"], row["drive"]), (12, 3, 1))
        word = self.report["P12_witness"]["chain_least_first"][-1]
        self.assertNotEqual(sum(word[1:]) % 1633, seed_residue(1634, len(word)))

    def test_corrupted_twelve_predecessor_chain_is_rejected(self):
        witness = deepcopy(self.report["P12_witness"])
        witness["chain_least_first"][5][3] ^= 1
        with self.assertRaises(AssertionError):
            validate_witness(witness)

    def test_deepest_frontier_reconstruction(self):
        result = audit_frontier(self.report["frontier"])
        self.assertEqual(result["positive_drive_depth_bound"], 7)
        self.assertEqual(result["surviving_pairs_reconstructed"], 1636)

    def test_modular_sum_encoding_has_enough_bits(self):
        problem = seed_constrained_problem(1634, 11, 10, decision_depth=3, timeout_ms=1)
        constraint = problem["seed_modulus_constraint"]
        self.assertGreater(2**constraint["sum_bit_width"], 9*1633)
        self.assertEqual(constraint["residue"], seed_residue(1634, 10))
        self.assertIn("(assert (or ", problem["smt2"])


if __name__ == "__main__":
    unittest.main()
