"""Independent theorem, automaton-language, corruption, and cap controls."""

from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from lychrelf.binary_three_cluster_lift import bounded_three_cluster_lifts, controls
from scripts.validate_binary_three_clusters import audit_product_record, verify_payload

ROOT = Path(__file__).resolve().parents[1]


class BinaryThreeClusterTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.payload = json.loads(gzip.decompress(
            (ROOT/"results/binary_three_cluster_certificate.json.gz").read_bytes()))

    def test_complete_independent_normal_form_certificate(self):
        report = verify_payload(self.payload)
        self.assertEqual(report["macro_product_boundary_equalities"], 13)
        self.assertEqual(report["normalized_control_boundary_equalities"], [14, 15])
        self.assertEqual([row["sources"] for row in report["forced_boundary_prefixes"]["phases"]],
                         [236, 286, 424])

    def test_automaton_positive_gap_and_normalized_language(self):
        def accepts(a, b, c, **options):
            _, edges = controls(**options)
            word = (1,)+(0,)*a+(1,)+(0,)*b+(1, 1)+(0,)*c
            states = {(0, 0)}
            for first in word:
                states = {target for source, target, label in edges
                          if label == first and source in states}
            return (0, 0) in states
        for a, b, c in ((1, 1, 1), (2, 3, 4), (7, 11, 257)):
            self.assertTrue(accepts(a, b, c))
        for a, b, c in ((0, 1, 4), (1, 0, 4), (1, 1, 0)):
            self.assertFalse(accepts(a, b, c))
        for c in (4, 5, 257):
            self.assertTrue(accepts(1, 1, c, singleton_gaps="one", minimum_double_gap=4))
        for a, b, c in ((2, 1, 4), (1, 2, 4), (1, 1, 3)):
            self.assertFalse(accepts(a, b, c, singleton_gaps="one", minimum_double_gap=4))

    def test_every_resource_cap_is_incomplete(self):
        for cap in ("candidate_states", "pair_evaluations", "graph_edges"):
            with self.subTest(cap=cap):
                record = bounded_three_cluster_lifts(maximum_width=3, caps={cap: 1})
                self.assertEqual(record["status"], "cap_incomplete")
                self.assertEqual(record["unexpanded_frontier"]["cap"], cap)
                self.assertEqual(record["layers"], [])
        with patch("lychrelf.binary_three_cluster_lift.monotonic", side_effect=[0]+[2]*50):
            record = bounded_three_cluster_lifts(maximum_width=3, caps={"seconds_per_layer": 1})
        self.assertEqual(record["status"], "cap_incomplete")
        self.assertEqual(record["unexpanded_frontier"]["cap"], "seconds_per_layer")
        self.assertEqual(record["layers"], [])

    def test_rejects_pair_control_retention_and_rank_corruption(self):
        original = bounded_three_cluster_lifts(maximum_width=3)
        for kind in ("pair", "control", "retained", "rank"):
            with self.subTest(kind=kind):
                record = deepcopy(original)
                layer = record["layers"][0]
                if kind == "pair":
                    next(row for row in layer["pair_table"] if row[3])[3].pop()
                elif kind == "control":
                    record["control_edges"].pop()
                elif kind == "retained":
                    layer["retained_indices"].pop()
                else:
                    layer["component_ranks"] = [0]*len(layer["components"])
                with self.assertRaises(AssertionError):
                    audit_product_record(record)

    def test_pure_ordinary_gap_cycle_does_not_certify_cluster_recurrence(self):
        record = bounded_three_cluster_lifts(maximum_width=3)
        layer = record["layers"][0]
        kept = set(layer["retained_indices"])
        membership = {v: c for c, component in enumerate(layer["components"]) for v in component}
        cyclic = {v for source, target, _ in layer["edges"]
                  if membership[source] == membership[target] for v in (source, target)}
        pure_gap = cyclic-kept
        self.assertEqual(len(pure_gap), 2)
        self.assertTrue(all(layer["states"][v][1] != 0 for v in pure_gap))
        layer["retained_indices"] = sorted(cyclic)
        with self.assertRaises(AssertionError):
            audit_product_record(record)


if __name__ == "__main__":
    unittest.main()
