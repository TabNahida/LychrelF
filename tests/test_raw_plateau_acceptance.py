"""Acceptance preservation, sentinel semantics, and complete-graph controls."""

import unittest
from unittest.mock import patch

from lychrelf.raw_plateau_acceptance import DEAD, PrunedRawPlateauImage
from lychrelf.raw_plateau_images import (
    contains_digits,
    critical_prefix_graph,
    one_predecessor_family,
    raw_plateau_language,
)
from scripts.review_raw_plateau_images import digits, scalar_image


class RawPlateauAcceptanceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.primary = PrunedRawPlateauImage(1634, 6)
        cls.primary_graph = critical_prefix_graph(cls.primary)

    def test_complete_small_membership_matches_scalar_arithmetic_and_raw_language(self):
        accepted_parities = set()
        checked = 0
        for base in (3, 6):
            for depth in (1, 2, 3):
                original = raw_plateau_language(base, depth)
                reduced = PrunedRawPlateauImage(base, depth)
                for width in range(2, 7):
                    expected, source_width = set(), width-depth
                    if source_width > 0:
                        for value in range(1, base**source_width, base):
                            for phase in range(depth):
                                value = scalar_image(value, base, source_width+phase)
                                if value is None or value % base != 1:
                                    break
                            else:
                                expected.add(value)
                    for value in range(1, base**width, base):
                        word = digits(value, base, width)
                        accepted = value in expected
                        self.assertEqual(contains_digits(original, word), accepted,
                                         (base, depth, word, "unpruned"))
                        self.assertEqual(contains_digits(reduced, word), accepted,
                                         (base, depth, word, "pruned"))
                        checked += 1
                        if accepted and depth > 1:
                            accepted_parities.add(width % 2)
        self.assertEqual(checked, 29079)
        self.assertEqual(accepted_parities, {0, 1})

    def test_base_depth_preserves_the_unbounded_explicit_family(self):
        for base in (6, 14, 1634):
            language = PrunedRawPlateauImage(base, 1)
            for repetitions in (0, 1, 5):
                for drive in (0, 1):
                    _, word = one_predecessor_family(base, repetitions, drive)
                    self.assertTrue(contains_digits(language, word))
            # A depth-one mask is deliberately not declared coaccessible.
            untouched = (1, 0, 0)
            self.assertIs(language.reduce_state(1, untouched), untouched)

    def test_dead_is_distinct_from_both_initial_sentinels_and_public_rejection(self):
        language = PrunedRawPlateauImage(6, 2)
        self.assertIsNot(DEAD, None)
        self.assertIs(language.initial, None)
        self.assertIs(language.reduce_state(2, language.initial), None)
        raw_initial = (1, 0, frozenset({None}))
        self.assertEqual(language.reduce_state(2, raw_initial), raw_initial)
        self.assertIs(language.reduce_state(2, (1, 0, frozenset())), DEAD)
        delayed_zero = (0, 0, frozenset({(0, 0, 0, None)}))
        self.assertIs(language.reduce_state(2, delayed_zero), DEAD)

        removed_edges = 0
        for previous_high, state in self.primary_graph["states"]:
            low = 1633-previous_high
            for high in self.primary.high_options(low, state):
                original_target = self.primary.original.step(low, high, state)
                target = self.primary.step(low, high, state)
                if original_target is not None and target is None:
                    removed_edges += 1
                    self.assertIs(self.primary.reduce_state(6, original_target), DEAD)
                self.assertIsNot(target, DEAD)
        self.assertGreater(removed_edges, 0)

    def test_complete_primary_graph_improves_the_bound_without_changing_depth(self):
        original = critical_prefix_graph(raw_plateau_language(1634, 6))["summary"]
        reduced = self.primary_graph["summary"]
        self.assertTrue(original["complete"] and reduced["complete"])
        self.assertTrue(original["acyclic"] and reduced["acyclic"])
        self.assertEqual(original["raw_predecessor_depth"], 6)
        self.assertEqual(reduced["raw_predecessor_depth"], 6)
        self.assertEqual((original["states"], original["edges"],
                          original["maximum_critical_edges"],
                          original["first_decisive_inner_depth_bound"]), (72, 70, 12, 13))
        self.assertEqual((reduced["states"], reduced["edges"],
                          reduced["maximum_critical_edges"],
                          reduced["first_decisive_inner_depth_bound"]), (52, 50, 9, 10))
        self.assertTrue(any(result is DEAD for result in self.primary.reduction_records.values()))

    def test_state_and_time_caps_leave_a_frontier_without_a_depth_bound(self):
        capped = critical_prefix_graph(PrunedRawPlateauImage(1634, 6), maximum_states=1)
        with patch("lychrelf.raw_plateau_images.time.monotonic", side_effect=(0, 2, 3)):
            timed = critical_prefix_graph(PrunedRawPlateauImage(1634, 6), maximum_seconds=1)
        for graph, reason in ((capped, "state_limit"), (timed, "time_limit")):
            summary = graph["summary"]
            self.assertFalse(summary["complete"])
            self.assertEqual(summary["stop_reason"], reason)
            self.assertGreater(summary["states"], summary["expanded_states"])
            self.assertNotIn("acyclic", summary)
            self.assertNotIn("maximum_critical_edges", summary)
            self.assertNotIn("first_decisive_inner_depth_bound", summary)


if __name__ == "__main__":
    unittest.main()
