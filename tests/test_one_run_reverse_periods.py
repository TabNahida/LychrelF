"""Reverse edges checked against complete small forward state spaces."""

from collections import defaultdict
from itertools import product
import unittest

from lychrelf.one_run_periods import boundary_edges
from lychrelf.one_run_reverse_periods import boundary_predecessors, reverse_one_run_period_graph


class ReverseOneRunPeriodTests(unittest.TestCase):
    def test_complete_small_edge_sets_are_exact_in_both_directions(self):
        for base in (3, 4, 7):
            for overflow in ((0, 1), (1, 1)):
                states = [bits+buffers for bits in product((0, 1), repeat=4)
                          for buffers in product(range(base), repeat=sum(overflow))]
                for first in (False, True):
                    predecessors = defaultdict(set)
                    for source in states:
                        for edge in boundary_edges(base, overflow, source, first_layer=first):
                            predecessors[edge["target_state"]].add(
                                (source, edge["mismatch_mask"], edge["low_digits"], edge["high_digits"]))
                    for target in states:
                        actual = {(e["source_state"], e["mismatch_mask"], e["low_digits"], e["high_digits"])
                                  for e in boundary_predecessors(base, overflow, target, first_layer=first)}
                        self.assertEqual(actual, predecessors[target])

    def test_known_positive_control_reaches_canonical_exterior(self):
        report = reverse_one_run_period_graph(4, (2, 1)*3, (0, 1, 1, 0, 0, 1))
        self.assertTrue(report["graph_exhausted"])
        self.assertEqual(report["reverse_reachable_states"], 429)
        self.assertEqual(report["expanded_edges"], 435)
        self.assertTrue(report["canonical_exterior_entries"])
        self.assertEqual(report["status"], "canonical_exterior_reaches_bulk_nonpalindromicity_not_checked")

    def test_negative_case_and_state_limit_keep_distinct_statuses(self):
        case = (6, (1, 2, 4, 3), (0, 1, 0, 1))
        report = reverse_one_run_period_graph(*case)
        self.assertTrue(report["graph_exhausted"])
        self.assertEqual(report["reverse_reachable_states"], 175)
        self.assertFalse(report["canonical_exterior_entries"])
        limited = reverse_one_run_period_graph(*case, max_states=1)
        self.assertFalse(limited["graph_exhausted"])
        self.assertEqual(limited["status"], "unresolved_state_limit")


if __name__ == "__main__":
    unittest.main()
