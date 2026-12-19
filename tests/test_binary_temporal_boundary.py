"""Audits of fixed-temporal boundary exclusion and its positive control."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

from lychrelf.binary_temporal_boundary import complete_radial_graph, radial_edges

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))
from validate_binary_temporal_boundaries import direct_edges, validate_row


class BinaryTemporalBoundaryTests(unittest.TestCase):
    def test_independent_transition_enumeration(self):
        # Arbitrary states, including unreachable ones, exercise both shifts.
        for overflow in ((0, 1), (1, 1), (0, 0)):
            delta = sum(v << t for t, v in enumerate(overflow))
            for c in range(4):
                for d in range(4):
                    for k in range(4):
                        if k & ~delta:
                            continue
                        for leading in (False, True):
                            self.assertEqual(set(radial_edges(overflow, (c, d, k), leading=leading)),
                                             direct_edges(overflow, (c, d, k), leading))

    def test_rank_certificate_and_high_shift_tampering(self):
        data = json.loads((ROOT/"results/binary_temporal_boundaries.json").read_text())
        row = data["cases"][0]
        self.assertEqual(validate_row(row)["maximum_matching_outer_width"], 6)
        changed = deepcopy(row)
        changed["ranks"] = [1]*len(changed["states"])
        with self.assertRaises(AssertionError):
            validate_row(changed)
        changed = deepcopy(row)
        edge = next(edge for state in changed["states"] for edge in state["edges"])
        edge[2] ^= 1
        with self.assertRaises(AssertionError):
            validate_row(changed)

    def test_alternating_positive_control(self):
        graph = complete_radial_graph((0, 1, 0, 1))
        self.assertFalse(graph["acyclic"])
        row = next(row for row in graph["states"] if row["state"] == (10, 5, 10))
        index = graph["states"].index(row)
        self.assertIn((index, 10, 5), row["edges"])

    def test_cap_cannot_be_reported_as_an_exclusion(self):
        with self.assertRaises(RuntimeError):
            complete_radial_graph((0, 1, 0, 1, 1, 1, 1, 1), state_cap=1)


if __name__ == "__main__":
    unittest.main()
