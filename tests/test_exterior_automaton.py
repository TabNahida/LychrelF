"""Endpoint equations, potential certificates, and cyclic phase reduction."""

from itertools import product
import unittest

from lychrelf.exterior_automaton import (
    bulk_preserving_rotation_representative, exterior_cycle_bound, exterior_edges,
    exterior_pattern_admits_cycle, exterior_period_growths,
)
from lychrelf.one_run_periods import _validated, boundary_edges


class ExteriorAutomatonTests(unittest.TestCase):
    def test_actual_reverse_add_endpoints_are_contained(self):
        for base in range(3, 8):
            edges = {(edge["source"], edge["target"], edge["overflow"]) for edge in exterior_edges(base)}
            for value in range(base, base**4):
                digits = []
                rest = value
                while rest:
                    rest, digit = divmod(rest, base)
                    digits.append(digit)
                reversal = 0
                for digit in digits:
                    reversal = reversal*base+digit
                output, result_digits = value+reversal, []
                while output:
                    output, digit = divmod(output, base)
                    result_digits.append(digit)
                actual = ((digits[0], digits[-1]), (result_digits[0], result_digits[-1]),
                          len(result_digits)-len(digits))
                self.assertIn(actual, edges)

    def test_potentials_certify_both_bounds_and_reject_false_bound(self):
        for coefficients in ((3, -1), (-2, 1)):
            report = exterior_cycle_bound(6, *coefficients)
            self.assertTrue(report["certified"])
            self.assertEqual(len(report["potentials"]), 30)
            self.assertEqual(len(report["edges"]), 60)
            self.assertTrue(all(edge["reduced_cost"] >= 0 for edge in report["edges"]))
        self.assertFalse(exterior_cycle_bound(6, 2, -1)["certified"])
        self.assertFalse(exterior_cycle_bound(6, -3, 1)["certified"])

    def test_endpoint_walks_equal_radial_first_layer_existence(self):
        for period in (4, 8):
            for pattern in product((0, 1), repeat=period):
                if not any(pattern):
                    continue
                _, overflow, _ = _validated(6, (1, 2, 4, 3)*(period//4), pattern, 1)
                initial = (0,)*period+overflow+(1,)*sum(overflow)
                radial = next(boundary_edges(6, overflow, initial, first_layer=True), None) is not None
                self.assertEqual(exterior_pattern_admits_cycle(6, pattern), radial)

    def test_period_sixteen_and_twenty_growth_spectra(self):
        self.assertEqual(exterior_period_growths(6, 16), [6, 7, 8])
        self.assertEqual(exterior_period_growths(6, 20), [7, 8, 9, 10])

    def test_rotations_preserve_bulk_alignment(self):
        pattern = (0, 1, 1, 0, 1, 1, 1, 0)
        expected = min(pattern, pattern[4:]+pattern[:4])
        self.assertEqual(bulk_preserving_rotation_representative(pattern, 4), expected)
        self.assertEqual(bulk_preserving_rotation_representative(pattern[4:]+pattern[:4], 4), expected)
        with self.assertRaises(ValueError):
            bulk_preserving_rotation_representative(pattern, 3)


if __name__ == "__main__":
    unittest.main()
