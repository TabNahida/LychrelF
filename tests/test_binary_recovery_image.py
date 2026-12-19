"""Finite centers, rejected language lifts, complete graphs, and cap scope."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.binary_recovery_image import recovery_batch
from scripts.validate_binary_recovery_image import (
    membership, read_pairs, validate, verify_batch, verify_stage,
)

ROOT = Path(__file__).resolve().parents[1]


class RecoveryImageTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = json.loads(gzip.decompress((ROOT / "results/binary_recovery_image_certificate.json.gz").read_bytes()))
        cls.dfa = cls.certificate["stages"][-1]["automaton"]

    def test_images_bounds_modulus_and_frozen_checkpoint(self):
        report = validate(self.certificate, check_arithmetic=False)
        self.assertEqual(report["preserved_non_overview_bindings"], 934)
        self.assertEqual([batch.get("all_middle_return_bound") for batch in report["batches"]], [7, 51, None, None])
        self.assertTrue(report["modular_language_check"]["all_outputs_divisible_by_three"])

    def test_center_acceptance_cannot_be_dropped(self):
        stage = copy.deepcopy(self.certificate["stages"][-1])
        stage["automaton"]["accepting"] = []
        with self.assertRaises(AssertionError):
            verify_stage(self.certificate["stages"][-2]["automaton"], stage)

    def test_guards_and_modulus_do_not_replace_exact_image(self):
        self.assertTrue(membership(self.dfa, 0, 4))
        self.assertFalse(membership(self.dfa, 72, 10))
        self.assertEqual(read_pairs(self.dfa, 8, 2, 5), -1)

    def test_missing_return_edge_is_rejected_by_arithmetic(self):
        batch = copy.deepcopy(self.certificate["batches"][0])
        batch["layers"][3]["edges"].pop()
        with self.assertRaises(AssertionError):
            verify_batch(batch, self.dfa)

    def test_wrong_image_state_is_rejected(self):
        batch = copy.deepcopy(self.certificate["batches"][0])
        batch["layers"][4]["image_dfa_states"][0] += 1
        with self.assertRaises(AssertionError):
            verify_batch(batch, self.dfa, check_arithmetic=False)

    def test_unsupported_return_bound_is_rejected(self):
        batch = copy.deepcopy(self.certificate["batches"][0])
        batch["image_guarded_return_bound"] -= 1
        with self.assertRaises(AssertionError):
            verify_batch(batch, self.dfa, check_arithmetic=False)

    def test_incomplete_gap_two_batch_has_no_bound(self):
        batch = copy.deepcopy(self.certificate["batches"][2])
        batch["all_middle_return_bound"] = 100
        with self.assertRaises(AssertionError):
            verify_batch(batch, self.dfa, check_arithmetic=False)

    def test_reduced_candidate_cap_stops_without_a_bound(self):
        dfa = self.dfa["rows"], set(self.dfa["accepting"]), self.dfa["start"]
        result = recovery_batch(dfa, (0,), candidate_cap=3)
        self.assertEqual(result["status"], "candidate_cap_incomplete")
        self.assertEqual(result["frontier"], {"width": 4, "raw_lifts": 4, "candidate_states": 4})
        self.assertNotIn("all_middle_return_bound", result)


if __name__ == "__main__":
    unittest.main()
