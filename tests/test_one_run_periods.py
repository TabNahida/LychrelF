"""Exact period graphs, complete negative decisions, and positive controls."""

from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import unittest

from lychrelf.core import digits_from_int, int_from_digits, is_palindrome, reverse_add
from lychrelf.one_run_periods import (
    _affine_boundary_edges, boundary_edges, one_run_period_graph,
)


def edge_set(function, base, overflow, state, first=False):
    return {(e["target_state"], e["mismatch_mask"], e["low_digits"], e["high_digits"])
            for e in function(base, overflow, state, first_layer=first)}


class OneRunPeriodTests(unittest.TestCase):
    def test_discovered_control_equals_all_phases_of_stored_reference(self):
        root = Path(__file__).resolve().parents[1]
        reference = json.loads((root/'results/one_run_boundary_analysis.json').read_text())
        phases = reference['known_base_four_control']['exact_boundary_certificate']['phase_checks']
        discovered = json.loads((root/'results/one_run_period_graphs.json').read_text())
        phases_new = discovered['known_base_four_positive_control']['report']['family']['phases']
        self.assertEqual(len(phases_new),6)
        for i,phase in enumerate(phases_new):
            ref = phases[(i+2)%6]
            shift = -1+3*((i+2)//6)
            for key in ('coefficients','reverse_coefficients'):
                a,c = map(Fraction,ref[key])
                expected = (a*Fraction(4)**shift,c)
                self.assertEqual(tuple(map(Fraction,phase[key])),expected)

    def test_all_base_six_period_four_overflow_graphs_exhaust(self):
        total = 0
        for overflow in product((0, 1), repeat=4):
            if not any(overflow):
                continue
            report = one_run_period_graph(6, (1, 2, 4, 3), overflow)
            self.assertEqual(report["status"], "no_one_run_cycle_for_this_period_and_overflow_pattern")
            self.assertTrue(report["graph_exhausted"])
            self.assertIsNone(report["boundary_width_bound"])
            self.assertEqual(report["reachable_bulk_mismatch_masks"], [])
            pattern = report["overflow_pattern"]
            self.assertEqual(edge_set(boundary_edges, 6, pattern, report["initial_state"], True),
                             edge_set(_affine_boundary_edges, 6, pattern, report["initial_state"], True))
            for node in report["nodes"]:
                self.assertTrue(node["expanded"])
                self.assertEqual(edge_set(boundary_edges, 6, pattern, node["state"]),
                                 edge_set(_affine_boundary_edges, 6, pattern, node["state"]))
            total += report["reachable_state_mask_pairs"]
        self.assertEqual(total, 136)

    def test_known_base_four_family_is_discovered_and_matches_actual_digits(self):
        report = one_run_period_graph(4, (2, 1, 2, 1, 2, 1), (0, 1, 1, 0, 0, 1))
        self.assertEqual(report["status"], "verified_one_run_period_family")
        family = report["family"]
        self.assertEqual(family["boundary_pair_width"], 13)
        self.assertEqual(family["period"], 6)
        self.assertEqual(family["parameter_growth"], 3)
        self.assertEqual(family["minimum_parameter"], 1)
        self.assertEqual(report["nodes"][report["accepting_node_id"]]["mismatch_mask"], 63)
        for parameter in (1, 2, 8):
            first = None
            actual = None
            for phase in family["phases"]:
                a, c = map(Fraction, phase["coefficients"])
                expected = a*4**parameter+c
                self.assertEqual(expected.denominator, 1)
                if actual is None:
                    actual = int(expected)
                    first = (a, c)
                self.assertEqual(actual, expected)
                word = (phase["prefix_digits_most_first"]
                        + [phase["bulk_digit"]]*(parameter+phase["run_length"]["constant"])
                        + phase["suffix_digits_most_first"])
                self.assertEqual(list(digits_from_int(actual, 4))[::-1], word)
                self.assertFalse(is_palindrome(word))
                actual = int_from_digits(reverse_add(word[::-1], 4).result, 4)
            self.assertEqual(actual, first[0]*4**(parameter+3)+first[1])

    def test_state_limit_does_not_create_an_obstruction(self):
        report = one_run_period_graph(6, (1, 2, 4, 3), (0, 1, 0, 1), max_states=1)
        self.assertEqual(report["status"], "unresolved_state_limit")
        self.assertFalse(report["graph_exhausted"])
        self.assertNotIn("family", report)

    def test_first_layer_requires_canonical_leading_digits(self):
        report = one_run_period_graph(7, (2, 4), (0, 1))
        for edge in report["initial_edges"]:
            self.assertTrue(all(d > 0 for d in edge["high_digits"]))
        # A later radial layer may contain zeros; no blanket leading-zero
        # rule is accidentally imposed on the whole boundary graph.
        self.assertTrue(any(0 in edge["high_digits"] for node in report["nodes"] for edge in node["edges"]))

    def test_invalid_period_inputs_are_rejected(self):
        for base, digits, overflow in ((2, (1,), (1,)), (6, (), ()),
                                      (6, (1, 2, 4, 3), (0, 0, 0, 0)),
                                      (6, (1, 2), (0, 1)), (6, (0, 0), (0, 1)),
                                      (7, (2, 4), (1, 2)), (7, (2, 4), (1,))):
            with self.subTest(base=base, digits=digits, overflow=overflow), self.assertRaises(ValueError):
                one_run_period_graph(base, digits, overflow)
        with self.assertRaises(ValueError):
            one_run_period_graph(7, (2, 4), (0, 1), max_states=0)


if __name__ == "__main__":
    unittest.main()
