"""Completeness, finite centers, and sharpness of the universal wait lemma."""
import copy
import json
from pathlib import Path
import unittest

from lychrelf.binary_waiting_absorption import build_certificate
from scripts.validate_binary_waiting_absorption import check_controls, verify_graph

ROOT = Path(__file__).resolve().parents[1]


class WaitingAbsorptionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = json.loads((ROOT / "results/binary_waiting_absorption_certificate.json").read_text())

    def test_complete_graph_and_whole_integer_controls(self):
        self.assertEqual(verify_graph(self.certificate)["reachable_states"], 16)
        self.assertEqual(check_controls(self.certificate["bounded_controls"])["initial_middles"], 8191)

    def test_producer_rebuilds_exact_certificate(self):
        saved = {key: value for key, value in self.certificate.items() if key != "source_hashes"}
        self.assertEqual(json.loads(json.dumps(build_certificate())), saved)

    def test_missing_transition_is_rejected(self):
        changed = copy.deepcopy(self.certificate)
        next(row for row in changed["states"] if row["row"])["row"].pop()
        with self.assertRaises(AssertionError):
            verify_graph(changed)

    def test_changed_center_or_omitted_root_is_rejected(self):
        changed = copy.deepcopy(self.certificate)
        changed["states"][0]["center_mask"] = 1
        with self.assertRaises(AssertionError):
            verify_graph(changed)
        changed = copy.deepcopy(self.certificate)
        changed["bad_roots"].pop()
        with self.assertRaises(AssertionError):
            verify_graph(changed)


if __name__ == "__main__":
    unittest.main()
