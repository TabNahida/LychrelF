"""Proof integrity, arbitrary-gap coverage, and deterministic cap controls."""

from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from lychrelf.binary_mixed_pulses import bounded_mixed_lifts
from scripts.validate_binary_mixed_pulses import audit_layer, audit_record, verify_payload

ROOT = Path(__file__).resolve().parents[1]


class BinaryMixedPulseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.payload = json.loads(gzip.decompress((ROOT/"results/binary_mixed_pulses.json.gz").read_bytes()))

    def test_complete_parameterized_certificate(self):
        report = verify_payload(self.payload)
        self.assertEqual(report["theorem_layers"][-1]["width"], 27)
        self.assertEqual(report["theorem_totals"]["macro_edges"], 194395)
        self.assertEqual(report["intermediate_singleton_gap_restriction"]["recurrent_singleton_sources"], 12)

    def test_every_resource_cap_remains_incomplete(self):
        for name in ("candidate_states", "pair_states", "pair_evaluations", "closure_visits", "macro_edges"):
            with self.subTest(cap=name):
                record = bounded_mixed_lifts(maximum_width=3, caps={name: 1})
                self.assertEqual(record["status"], "cap_incomplete")
                self.assertEqual(record["unexpanded_frontier"]["cap"], name)
                self.assertEqual(record["layers"], [])
        with patch("lychrelf.binary_mixed_pulses.monotonic", side_effect=[0]+[2]*50):
            record = bounded_mixed_lifts(maximum_width=3, caps={"seconds_per_layer": 1})
        self.assertEqual(record["status"], "cap_incomplete")
        self.assertEqual(record["unexpanded_frontier"]["cap"], "seconds_per_layer")
        limited = bounded_mixed_lifts(maximum_width=3)
        self.assertEqual(limited["status"], "nonempty_at_width_limit")
        self.assertEqual(limited["unexpanded_frontier"]["width"], 4)

    def test_unrestricted_union_and_alternating_controls_survive(self):
        control = self.payload["unrestricted_union_control"]["layers"][-1]
        states = [tuple(state) for state in control["states"]]
        a, b = states.index((0, 2, 111)), states.index((0, 6, 98))
        self.assertIn([a, b, 2], control["edges"])
        self.assertIn([b, a, 1], control["edges"])
        self.assertIn(a, control["retained_indices"])
        self.assertIn(b, control["retained_indices"])
        self.assertEqual(len(self.payload["alternating_addition_control"]["layers"][-1]["retained_indices"]), 3)

    def test_positive_gap_closure_is_not_truncated_to_three_pairs(self):
        isolated = bounded_mixed_lifts(((1,),), maximum_width=7)
        audit_record(isolated, expected_runs=((1,),), expected_empty=False)
        layer = isolated["layers"][-1]
        source = layer["states"].index((0, 122, 95))
        self.assertIn((source, source, 1), layer["edges"])
        # The previously verified width-seven S_7 return needs four A pairs.
        table = {(x, y, d): set(map(tuple, targets)) for x, y, d, targets in layer["pair_table"]}
        reached = table[122, 95, 1]
        for gap in range(1, 5):
            reached = {target for state in reached for target in table[state[0], state[1], 0]}
            self.assertEqual((122, 95) in reached, gap == 4)

    def test_pair_edges_macro_edges_and_scc_rank_corruption(self):
        original = bounded_mixed_lifts(maximum_width=3)
        for kind in ("pair", "macro", "retained"):
            record = deepcopy(original)
            layer = record["layers"][0]
            if kind == "pair":
                next(row for row in layer["pair_table"] if row[3])[3].pop()
            elif kind == "macro":
                layer["edges"].pop()
            else:
                layer["retained_indices"].pop()
            with self.assertRaises(AssertionError):
                audit_record(record, expected_runs=((1,), (2,)), expected_empty=False)
        layer = deepcopy(self.payload["alternating_clusters"]["layers"][-1])
        layer["component_ranks"] = [0]*len(layer["components"])
        with self.assertRaises(AssertionError):
            audit_layer(layer, [tuple(state) for state in layer["states"]], [(1,), (2,)])


if __name__ == "__main__":
    unittest.main()
