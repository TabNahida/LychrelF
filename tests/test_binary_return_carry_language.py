"""Independent arithmetic, mutation checks, and explicit frontier limits."""
import copy
import json
from pathlib import Path
import unittest

from lychrelf.binary_return_carry_language import labeled_step
from scripts.validate_binary_return_carry_language import (
    PREFIX, LOOP, SUFFIX, full_block_labeled, reference_controls, verify_language, verify_probe,
)

ROOT = Path(__file__).resolve().parents[1]


class ReturnCarryLanguageTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = json.loads((ROOT / "results/binary_return_carry_language_certificate.json").read_text())

    def test_labeled_steps_match_full_exterior_arithmetic(self):
        walks = reference_controls()[1]
        for labels, rows in ((PREFIX + SUFFIX, walks[0]), (PREFIX + LOOP + SUFFIX, walks[1])):
            for label, row in zip(labels, rows):
                for low in range(8):
                    for high in range(8):
                        expected = [(8*u+v, central, carry) for (u, v), central, carry
                                    in full_block_labeled(3, (low, high), row)]
                        self.assertEqual(labeled_step((low, high), label[0], int(label[1])), expected)

    def test_complete_language_and_actual_gap_two_control(self):
        result = verify_language(self.certificate)
        self.assertEqual(result["macro_edges_checked"], 216)
        control = self.certificate["actual_controls"][2]
        self.assertEqual((control["gap"], control["seed"]), (2, "12584966"))
        probe = self.certificate["fixed_gap_two_probe"]
        self.assertEqual(probe["status"], "candidate_cap_incomplete")
        self.assertEqual(probe["frontier"], {"width": 14, "candidate_states": 1168})
        self.assertFalse(probe["uniform_bound_asserted"])

    def test_changed_carry_mask_rejected(self):
        bad = copy.deepcopy(self.certificate)
        bad["prefix_carry_sets_on_internal_returns"][0] = [0, 1]
        with self.assertRaises(AssertionError):
            verify_language(bad)

    def test_deleted_waiting_branch_rejected(self):
        bad = copy.deepcopy(self.certificate)
        next(row for row in bad["loop_adjacency"] if row).pop()
        with self.assertRaises(AssertionError):
            verify_language(bad)

    def test_relaxed_relation_does_not_assert_actual_infinity(self):
        bad = copy.deepcopy(self.certificate)
        bad["actual_infinite_completed_returns_asserted"] = True
        with self.assertRaises(AssertionError):
            verify_language(bad)

    def test_incomplete_probe_rejects_a_uniform_bound(self):
        bad = copy.deepcopy(self.certificate["fixed_gap_two_probe"])
        bad["uniform_bound_asserted"] = True
        with self.assertRaises(AssertionError):
            verify_probe(bad)

    def test_changed_probe_graph_digest_rejected(self):
        bad = copy.deepcopy(self.certificate["fixed_gap_two_probe"])
        bad["layers"][0]["complete_graph_sha256"] = "0" * 64
        with self.assertRaises(AssertionError):
            verify_probe(bad)


if __name__ == "__main__":
    unittest.main()
