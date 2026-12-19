"""Independent edge equations, shortest witnesses, and capped search status."""

from itertools import product
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from lychrelf.core_return_recurrence import initial_states, inward_edges
from search_core_return_bases import search_base
from validate_core_return_automaton import direct_return, independent_edges


class CoreReturnRecurrenceTests(unittest.TestCase):
    def test_arbitrary_binary_and_ternary_states_match_original_equations(self):
        for base in (2, 3):
            for digits in product(range(base), repeat=2):
                for bits in product((0, 1), repeat=8):
                    state = digits+bits
                    self.assertEqual(inward_edges(base, state), independent_edges(base, state))
        for base in (2, 3, 4, 25, 26, 1634, 2**127+6, 2**127+7):
            zero = (0, base-1, 0, 1, 1, 0, 0, 1, 1, 0)
            self.assertEqual(inward_edges(base, zero),
                             {(s, s[0], base-1, False) for s in initial_states(base)})

    def test_positive_negative_and_incomplete_searches(self):
        positive = search_base(1106)
        self.assertEqual(positive["status"], "exact_core_return_found")
        self.assertTrue(positive["minimum_core_width_certified"])
        core = positive["core"]
        self.assertEqual(core["width"], 12)
        self.assertTrue(direct_return(int(core["value"]), 1106, core["width"]))
        negative = search_base(170)
        self.assertEqual(negative["status"], "no_exact_core_return_at_any_width")
        self.assertTrue(negative["complete_reachable_graph"])
        incomplete = search_base(950, state_cap=10)
        self.assertEqual(incomplete["status"], "state_cap_incomplete")
        self.assertFalse(incomplete["complete_reachable_graph"])
        self.assertNotIn("core", incomplete)

    def test_rejected_domains(self):
        for base in (True, 0, 1, 4.0):
            with self.assertRaises(ValueError):
                initial_states(base)
        for state in ((0,)*9, (2,)+(0,)*9, (0, 0, 2)+(0,)*7):
            with self.assertRaises(ValueError):
                inward_edges(2, state)


if __name__ == "__main__":
    unittest.main()
