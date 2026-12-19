"""Raw predecessor membership, deep carry families, and graph-cap controls."""

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from lychrelf.radial_plateau import entering_high_carry, radial_sums
from lychrelf.raw_plateau_images import (
    contains_digits,
    critical_prefix_graph,
    one_predecessor_family,
    raw_plateau_language,
)
from review_raw_plateau_images import audit, scalar_image


def integer(word, base):
    value = 0
    for digit in reversed(word):
        value = base * value + digit
    return value


class RawPlateauImageTests(unittest.TestCase):
    def test_both_center_parities_against_scalar_predecessors(self):
        for base in (3, 6):
            for depth in (1, 2, 3):
                record = audit(base, depth, maximum_width=4)
                self.assertEqual(len(record["widths"]), 3)
                self.assertFalse(contains_digits(raw_plateau_language(base, depth), [1]))

    def test_one_predecessor_has_unbounded_decision_depth(self):
        for base in (6, 14, 26, 1634):
            language = raw_plateau_language(base, 1)
            for repetitions in (0, 1, 4, 16):
                for drive in (0, 1):
                    before, after = one_predecessor_family(base, repetitions, drive)
                    self.assertEqual(len(after), len(before) + 1)
                    self.assertEqual(
                        scalar_image(integer(before, base), base, len(before)),
                        integer(after, base),
                    )
                    self.assertTrue(contains_digits(language, after))
                    self.assertEqual((after[1], after[-1]), (base - 4, 1))
                    self.assertEqual(
                        entering_high_carry(radial_sums(after[1:]), len(after) - 1, base),
                        (drive, 2 * repetitions + 1),
                    )

    def test_six_predecessors_exclude_long_critical_paths(self):
        one = critical_prefix_graph(raw_plateau_language(1634, 1))
        six = critical_prefix_graph(raw_plateau_language(1634, 6))
        self.assertTrue(one["summary"]["complete"])
        self.assertFalse(one["summary"]["acyclic"])
        self.assertIsNone(one["summary"]["first_decisive_inner_depth_bound"])
        self.assertTrue(six["summary"]["complete"])
        self.assertTrue(six["summary"]["acyclic"])
        self.assertEqual(six["summary"]["states"], 72)
        self.assertEqual(six["summary"]["edges"], 70)
        self.assertEqual(six["summary"]["maximum_critical_edges"], 12)
        self.assertEqual(six["summary"]["first_decisive_inner_depth_bound"], 13)

    def test_unexpanded_frontier_cannot_become_a_depth_bound(self):
        graph = critical_prefix_graph(raw_plateau_language(14, 2), maximum_states=1)
        self.assertFalse(graph["summary"]["complete"])
        self.assertEqual(graph["summary"]["stop_reason"], "state_limit")
        self.assertGreater(graph["summary"]["states"], graph["summary"]["expanded_states"])
        self.assertNotIn("acyclic", graph["summary"])
        self.assertNotIn("first_decisive_inner_depth_bound", graph["summary"])


if __name__ == "__main__":
    unittest.main()
