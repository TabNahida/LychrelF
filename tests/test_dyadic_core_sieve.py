"""Independent full-graph, exceptional-branch, corruption and cap checks."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))

from certify_dyadic_core_sieve import construct
from validate_dyadic_core_sieve import audit_graph, verify_payload


class DyadicCoreSieveTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((ROOT/"results/dyadic_core_sieve.json").read_text())

    def test_complete_independent_sieve_including_small_base_branches(self):
        report = verify_payload(self.data)
        self.assertEqual(report["totals"]["states"], 643)
        self.assertEqual(report["totals"]["all_carry_choices"], 164608)
        self.assertEqual(report["graphs"][4]["accepted_bases"], [26])
        self.assertEqual(report["remaining_mod768_classes_after_mod3_filter"], 68)

    def test_rejects_dropped_singleton_edge_and_corrupted_domain(self):
        original = self.data["graphs"][0]
        for kind in ("singleton_edge", "domain", "acceptance"):
            with self.subTest(kind=kind):
                damaged = deepcopy(original)
                if kind == "singleton_edge":
                    nodes = damaged["states"]
                    source = next(row for row in nodes if any(
                        nodes[e["target"]]["domain"]["maximum_base"] is not None for e in row["edges"]))
                    source["edges"].pop(next(i for i, e in enumerate(source["edges"])
                        if nodes[e["target"]]["domain"]["maximum_base"] is not None))
                elif kind == "domain":
                    damaged["states"][0]["domain"]["minimum_base"] += 32
                else:
                    damaged["accepted_bases"] = [10]
                with self.assertRaises(AssertionError):
                    audit_graph(damaged)

    def test_capped_graph_never_enters_complete_validator(self):
        capped = construct(26, 128, state_threshold=4)
        self.assertEqual(capped["cap"], "state_threshold")
        self.assertEqual(capped["expanded_sources"], 0)
        with self.assertRaises(AssertionError):
            audit_graph(capped)
        with patch("certify_dyadic_core_sieve.monotonic", side_effect=[0, 2]):
            capped = construct(26, 128, seconds=1)
        self.assertEqual(capped["cap"], "seconds")
        self.assertEqual(capped["status"], "cap_incomplete")


if __name__ == "__main__":
    unittest.main()
