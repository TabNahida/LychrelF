"""Finite-center acceptance, independent rows, and incomplete-proof controls."""
import copy
import json
from pathlib import Path
import unittest

from lychrelf.binary_reinjection_structure import (
    actual_return, center_accepts, initial_state, modular_table, radial_edges, recognizes, zero_padding,
)
from scripts.validate_binary_reinjection_structure import (
    close_center, first_state, full_attempt, row_successors, verify_controls, verify_probe,
)

ROOT = Path(__file__).resolve().parents[1]


class ReinjectionStructureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = json.loads((ROOT / "results/binary_reinjection_structure_certificate.json").read_text())

    def test_positive_controls_include_both_templates(self):
        self.assertTrue(recognizes(44, 11, 0))
        self.assertTrue(recognizes(1260, 14, 1))
        self.assertFalse(recognizes(44, 11, 1))
        self.assertFalse(recognizes(0, 6, 0))
        verify_controls(self.certificate["center_recognizer_controls"])

    def test_independent_open_rows_and_centers(self):
        for bit in (0, 1):
            state = initial_state(bit)
            self.assertEqual(state, first_state(bit))
            for pair in ((0, 0), (0, 1), (1, 0), (1, 1)):
                targets = radial_edges(state, pair)
                self.assertEqual(targets, row_successors(state, pair))
                for target in targets[::max(1, len(targets) // 32)]:
                    for width, value in ((0, 0), (1, 0), (1, 1), (2, 2)):
                        self.assertEqual(center_accepts(target, width, value), close_center(target, width, value))

    def test_modular_residue_and_real_counterexample(self):
        self.assertEqual(len(modular_table()), 6)
        for middle, width in ((44, 11), (1260, 14), (16, 10), (199, 8)):
            start = 17 if (middle, width) == (199, 8) else 0
            row = actual_return(middle, width, start)
            independent = full_attempt(middle, width, start)
            self.assertEqual({k: v for k, v in row.items() if k != "nonpalindromic"}, independent)
            self.assertEqual(row["middle"] % 3, 0)
        self.assertEqual(zero_padding(540, 12), 2)

    def test_changed_center_acceptance_rejected(self):
        broken = copy.deepcopy(self.certificate["center_recognizer_controls"])
        broken[0]["accepted"] = False
        with self.assertRaises(AssertionError):
            verify_controls(broken)

    def test_capped_graph_cannot_claim_an_all_width_exclusion(self):
        broken = copy.deepcopy(self.certificate["capped_radial_probe"])
        broken["all_width_carry_exclusion_asserted"] = True
        with self.assertRaises(AssertionError):
            verify_probe(broken)


if __name__ == "__main__":
    unittest.main()
