"""Independent raw-column and arithmetic controls for local root windows."""
import unittest
from itertools import product
from math import isqrt

from lychrelf.odd_pulse_root_window import (
    constant, early_even_root_kills, even_root_survivor_values,
    local_window_half_bound, odd_local_path, qualifying_dyadic_exponents,
    root_reference,
)
from scripts.validate_odd_single_critical_depth import integer_columns


class RootWindowTests(unittest.TestCase):
    def tearDown(self):
        integer_columns.cache_clear()

    def test_even_two_column_raw_survivor_strips(self):
        for m in (27, 43):
            base = 2*m+1
            root_rows = set()
            for a, d, e, f in product((0, 1), repeat=4):
                for pending in range(2*m+1):
                    source = a, d, e, f, pending
                    for output in (0, m):
                        root_rows.update(target for _, target in integer_columns(base, source, output))
            values = {row[4]+row[2]-row[3] for row in root_rows}
            self.assertLessEqual(values, set(range(m+2)) | {base})
            survivors = set()
            for row in root_rows:
                if any(integer_columns(base, row, output) for output in (3*m-1, 4*m-1)):
                    survivors.add(row[4]+row[2]-row[3])
            self.assertLessEqual(survivors, even_root_survivor_values(m))
            self.assertTrue(survivors)
            for rho in survivors:
                minimum = min(abs(2*rho-2-h*m) for h in range(-7, 8, 2))
                self.assertGreaterEqual(minimum, m-6)

    def test_preceding_root_constants_and_timing(self):
        for m in (27, 443, 999):
            self.assertEqual(root_reference(m, -1), (1, 0, m-1))
            self.assertEqual((constant(m, -1, 0), constant(m, 0, 0)), (0, 3*m-1))
            self.assertEqual((constant(m, -1, 1), constant(m, 0, 1)), (2*m+1, m-2))
            for phase in (4, 6, 20, 100):
                self.assertEqual(early_even_root_kills(m, phase), 6*phase <= m+4)
                self.assertEqual(early_even_root_kills(m, phase, False), 2*phase <= m-4)

    def assert_raw_path(self, m, rows, complemented):
        base = 2*m+1
        rho = rows[0]['rho']
        source = (0, 0, 0, 0, rho)
        for row, following in zip(rows, rows[1:]):
            offset = row['offset']
            C = constant(m, offset, 1)
            if complemented:
                C = 3*m-C
            output = C+row['output_bit']*m
            self.assertEqual(row['rho']+following['rho'], output)
            candidates = [target for _, target in integer_columns(base, source, output)
                          if target[4]+target[2]-target[3] == following['rho']]
            self.assertTrue(candidates, (m, offset, source, output))
            source = candidates[0]
            c, d, r = row['reference']
            _, D, _ = following['reference']
            epsilon = 1-2*d if (offset+1) % 2 == 0 else c+D-1
            self.assertEqual(following['memory'], -row['memory']+2*epsilon)
            self.assertEqual(2*row['rho'], 2*r+row['memory']+row['height']*m)

    def test_explicit_two_sided_paths_with_complete_raw_edges(self):
        for radius in (2, 5, 8, 12):
            period = 2**radius
            bound = local_window_half_bound(radius)
            m = ((bound-3+period-1)//period)*period+3
            for complemented in (False, True):
                rows = odd_local_path(m, radius, complemented)
                self.assertEqual([row['offset'] for row in rows], list(range(-radius, radius+1)))
                self.assert_raw_path(m, rows, complemented)
                for row in rows:
                    self.assertLessEqual(abs(row['memory']), 2*abs(row['offset'])+1)

    def test_qualifying_odd_phase_prime_power_certificates(self):
        p, order = 6661, 2220
        self.assertTrue(all(p % divisor for divisor in range(2, isqrt(p)+1)))
        self.assertEqual(order, 2**2*3*5*37)
        self.assertEqual(pow(-2, order, p), 1)
        self.assertEqual([pow(-2, order//q, p) for q in (2, 3, 5, 37)],
                         [6660, 5312, 2144, 3468])
        self.assertEqual(pow(-2, order, p*p), 1+1751*p)
        self.assertEqual(pow(-2, 1560, p), 3*pow(5, -1, p) % p)
        self.assertEqual(pow(5, order, p), 5312)

    def test_dyadic_classes_without_constructing_large_bases(self):
        for radius in range(2, 33):
            residue, period = qualifying_dyadic_exponents(radius)
            self.assertEqual(period, 2**radius)
            self.assertEqual(residue % 4, 1)
            for multiplier in (0, 1, 2):
                self.assertEqual(pow(6661, residue+multiplier*period, 2**(radius+2)),
                                 21 % 2**(radius+2))

    def test_local_paths_on_actual_qualifying_moduli(self):
        for radius in (2, 3, 4):
            exponent, period = qualifying_dyadic_exponents(radius)
            while (6661**exponent-9)//4 < local_window_half_bound(radius):
                exponent += period
            m = (6661**exponent-9)//4
            self.assert_raw_path(m, odd_local_path(m, radius), False)

    def test_rejects_unproved_parameter_ranges(self):
        with self.assertRaises(ValueError):
            odd_local_path(443, 8)
        with self.assertRaises(ValueError):
            qualifying_dyadic_exponents(1)


if __name__ == '__main__':
    unittest.main()
