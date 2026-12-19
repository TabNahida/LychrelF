"""Checks of deferred carries, rotation quotients, and aggregate identities."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

from lychrelf.binary_temporal_boundary import radial_edges
from lychrelf.binary_temporal_quotient import (
    canonical_state, deferred_edges, quotient_graph, symmetry_rotations,
)

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))
from validate_binary_two_copy_boundaries import check_case, independent_targets


class BinaryTemporalQuotientTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.previous = json.loads((ROOT/"results/binary_temporal_boundaries.json").read_text())

    def test_deferred_choices_preserve_all_previous_labelled_edges(self):
        for graph in self.previous["cases"]+[self.previous["positive_control"]]:
            word = graph["overflow"]
            for row in graph["states"]:
                state = tuple(row["state"])
                actual = set(deferred_edges(word, state))
                self.assertEqual(actual, set(radial_edges(word, state)))
                self.assertEqual({target for target, _, _ in actual}, independent_targets(word, state))

    def test_rotation_quotient_matches_the_full_graph(self):
        full = self.previous["cases"][1]
        word = tuple(full["overflow"])
        rotations = symmetry_rotations(word)
        canon = lambda state: canonical_state(tuple(state), len(word), rotations)
        expected = {}
        for row in full["states"]:
            expected.setdefault(canon(row["state"]), set()).update(
                canon(full["states"][target]["state"]) for target, _, _ in row["edges"])
        quotient = quotient_graph(word)
        actual = {tuple(row[:3]): {tuple(quotient["rows"][target][:3]) for target in row[4]}
                  for row in quotient["rows"]}
        self.assertEqual(actual, expected)
        self.assertEqual(quotient["maximum_matching_outer_width"], full["maximum_matching_outer_width"])

    def test_caps_and_rank_tampering_remain_explicit(self):
        word = (0, 1, 1, 1, 0, 1, 1, 1)
        stopped = quotient_graph(word, state_cap=1)
        self.assertEqual(stopped["status"], "incomplete")
        self.assertEqual(stopped["stopping_reason"], "discovered_state_cap")
        self.assertGreater(stopped["unexpanded_states"], 0)
        self.assertIsNone(stopped["maximum_matching_outer_width"])
        valid = json.loads(json.dumps(quotient_graph(word)))
        check_case(valid)
        changed = deepcopy(valid)
        for row in changed["rows"]:
            row[3] = 1
        with self.assertRaises(AssertionError):
            check_case(changed)

    def test_general_aggregate_carry_identities(self):
        for graph in self.previous["cases"]+[self.previous["positive_control"]]:
            for row in graph["states"]:
                c, d, k = row["state"]
                C, D, K = c.bit_count(), d.bit_count(), k.bit_count()
                for target, lows, highs in row["edges"]:
                    cc, dd, kk = graph["states"][target]["state"]
                    self.assertEqual(2*cc.bit_count(), C+highs.bit_count())
                    self.assertEqual(dd.bit_count()-kk.bit_count(),
                                     2*(D-K)+K-lows.bit_count())


if __name__ == "__main__":
    unittest.main()
