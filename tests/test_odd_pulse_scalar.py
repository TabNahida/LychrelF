"""Check the scalar projection against independent literal raw columns."""
from itertools import product
import unittest

from lychrelf.odd_pulse_scalar import (
    boundary_values, occupancy_step, residue_occupancy, scalar_targets,
)
from scripts.validate_odd_single_critical_depth import integer_columns


class ScalarPulseTests(unittest.TestCase):
    def tearDown(self):
        integer_columns.cache_clear()

    def test_all_small_interior_sources_and_outputs(self):
        # Keep first carries fixed; only the required free e/f fiber is united.
        for base in range(3, 20, 2):
            m = base//2
            for rho, a, d in product(range(1, 2*m), (0, 1), (0, 1)):
                for output in range(4*m+1):
                    targets = {row for e, f in product((0, 1), repeat=2)
                               for _, row in integer_columns(
                                   base, (a, d, e, f, rho-e+f), output)}
                    projected = {row[4]+row[2]-row[3] for row in targets}
                    self.assertEqual(projected, scalar_targets(base, {rho}, [output]))
                    for value in projected-boundary_values(base):
                        self.assertEqual({row[2] for row in targets
                                          if row[4]+row[2]-row[3] == value}, {0, 1})
            integer_columns.cache_clear()

    def test_every_interior_edge_has_the_claimed_full_fiber(self):
        for base in range(3, 14, 2):
            m = base//2
            for rho, t, a, d, e in product(range(1, 2*m), range(1, 2*m), (0, 1), (0, 1), (0, 1)):
                D = (t-a) % 2
                expected = {((t-a-D)//2+base*d+m*f, (d, D, f, F, t-f+F))
                            for f, F in product((0, 1), repeat=2)}
                actual = {edge for f in (0, 1) for edge in integer_columns(
                          base, (a, d, e, f, rho-e+f), rho+t)}
                self.assertEqual(actual, expected)
            integer_columns.cache_clear()

    def test_occupancy_matches_scalar_including_boundary(self):
        for base in range(3, 32, 2):
            m = base//2
            for s in range(m):
                for levels in ({0}, {1}, {0, 1}):
                    values = {s+h*m for h in levels}
                    if not all(1 <= value < 2*m for value in values):
                        continue
                    self.assertEqual(residue_occupancy(base, values), (s, levels))
                    for C in range(3*m+1):
                        record = occupancy_step(base, s, levels, C)
                        expected = scalar_targets(base, values, (C, C+m))
                        self.assertEqual(record['targets'], expected)
                        self.assertEqual(record['boundary'], expected & boundary_values(base))

    def test_boundary_sources_are_rejected(self):
        for value in (-1, 0, 10, 11):
            with self.assertRaises(ValueError):
                scalar_targets(11, {value}, [5, 10])
        self.assertEqual(scalar_targets(11, set(), [5, 10]), set())


if __name__ == '__main__':
    unittest.main()
