"""Finite controls for the all-width two-cycle carry-language theorem."""

from itertools import product
import unittest

from lychrelf.binary_output_language import accepts
from lychrelf.binary_variable_returns import actual_gap_pair
from lychrelf.binary_waiting_attractor import branching_middle, two_cycle_dfa, two_cycle_language
from lychrelf.binary_waiting_loops import pad_middle


class WaitingAttractorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.dfa = two_cycle_dfa()
        cls.padded = two_cycle_dfa(True)

    @staticmethod
    def actual_return(x, n):
        first = actual_gap_pair(x, n)
        if first["kind"] != "loop":
            return False
        second = actual_gap_pair(first["middle"], first["middle_width"])
        return (second["kind"] == "loop"
                and (second["middle"], second["middle_width"]) == pad_middle(x, n))

    def test_exact_domain_and_centers(self):
        for n in range(11):
            for x in range(1 << n):
                expected = self.actual_return(x, n)
                self.assertEqual(accepts(self.padded, x, n), expected, (x, n))
                normalized = n >= 2 and x % 2 == 1 and x >= 1 << (n-1)
                self.assertEqual(accepts(self.dfa, x, n), expected and normalized, (x, n))

    def test_new_cycle_and_known_controls(self):
        for x, n in ((5, 3), (13, 4), (12448819, 24), (5043233, 23)):
            self.assertTrue(accepts(self.dfa, x, n))
            self.assertTrue(self.actual_return(x, n))
            for padding in (1, 3, 12):
                value, width = pad_middle(x, n, padding)
                self.assertFalse(accepts(self.dfa, value, width))
                self.assertTrue(accepts(self.padded, value, width))
        # Width is essential, as are both intermediate waiting domains.
        for x, n in ((3, 2), (5, 4), (0, 0), (1, 1), (33, 6)):
            self.assertFalse(accepts(self.padded, x, n))

    def test_independent_branch_choices(self):
        for count in range(6):
            values = set()
            for bits in product((0, 1), repeat=count):
                x, n = branching_middle(bits)
                self.assertEqual(n, 14*count+3)
                self.assertTrue(accepts(self.dfa, x, n))
                self.assertTrue(self.actual_return(x, n))
                values.add(x)
            self.assertEqual(len(values), 1 << count)
        with self.assertRaises(ValueError):
            branching_middle((2,))

    def test_complete_graph_size(self):
        self.assertEqual(two_cycle_language()["counts"], {
            "core_states": 128, "core_edges": 170, "nfa_states": 130,
            "reachable_subsets": 90, "dfa_states": 48})


if __name__ == "__main__":
    unittest.main()
