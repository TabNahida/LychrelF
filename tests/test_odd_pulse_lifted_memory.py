"""Focused reference algebra and bounds; raw replay has a separate validator."""
from itertools import product
from fractions import Fraction
import unittest

from lychrelf.odd_pulse_lifted_memory import (
    column_coefficients, early_killer_interval, lift_step, memory_bounds,
)
from lychrelf.odd_pulse_logarithmic_transient import three_a_killer


class LiftedMemoryTests(unittest.TestCase):
    def test_coefficients_from_reference_and_inner_carries(self):
        for m in (27, 35, 63, 443):
            base = 2*m+1
            ranges = {(0, 0): (0, m), (0, 1): (m, 2*m-2),
                      (1, 0): (2, m), (1, 1): (m, 2*m)}
            for c, d, D in product((0, 1), repeat=3):
                low, high = ranges[c, d]
                for pending in range(low, high+1):
                    r = pending+d-c
                    target = base*(1+d)-2*pending-1+c-2*D
                    target_low, target_high = ranges[d, D]
                    r_next = target+D-d
                    if not (target_low <= target <= target_high
                            and 1 <= r < 2*m and 1 <= r_next < 2*m):
                        continue
                    for phase in (2, 3):
                        a, inner_d = (c, 1-d) if phase == 2 else (1-c, d)
                        next_inner_d = (r_next-a) % 2
                        C = (r_next-a-next_inner_d)//2+base*inner_d
                        K, epsilon = column_coefficients(phase, c, d, D)
                        self.assertEqual(C-r-r_next, m*K+epsilon)
                        self.assertLessEqual(abs(epsilon), 1)

    def test_two_column_discrepancy_correction(self):
        for d, D, following_d, s in product((0, 1), (0, 1), (0, 1), (-5, 1, 7)):
            first, _ = lift_step(2, 0, d, D, s, 1, 0, 0)
            second, _ = lift_step(3, d, D, following_d, first, 1, 0, 0)
            self.assertEqual((second-2*following_d)-(s-2*d), 8*d-4)
        # A direct increment in s omits a real carry correction.
        first, _ = lift_step(2, 0, 1, 0, 1, -3, 0, 0)
        second, _ = lift_step(3, 1, 0, 0, first, 1, 0, 0)
        self.assertNotEqual(second-1, 8*1-4)

    def test_switches_preserve_mod_four_but_not_integer_memory(self):
        values = {lift_step(2, 0, 1, 0, 1, -3, 0, z)[0] for z in (-1, 0, 1)}
        self.assertEqual(values, {-7, -3, 1})
        self.assertEqual({s % 4 for s in values}, {1})

    def test_memory_interval_count(self):
        for phase in range(2, 200):
            bounds = memory_bounds(phase)
            radius = bounds['all_raw_paths']
            for residue in (1, 3):
                count = sum(s % 4 == residue for s in range(-radius, radius+1))
                self.assertEqual(count, bounds['memory_values_in_one_mod_four_class'])
            self.assertEqual(bounds['normalized_rows'], 72*phase-120)
            self.assertEqual(bounds['raw_rows'], 2*bounds['normalized_rows'])

    def test_at_most_three_normalized_values_per_memory(self):
        for m in (27, 35, 63):
            for r in range(1, 2*m):
                for s in (-101, -1, 1, 101):
                    values = {r+(s+h*m)//2 for h in range(-15, 16, 2)
                              if -1 <= r+(s+h*m)//2 <= 2*m+1}
                    self.assertLessEqual(len(values), 3)

    def test_early_interval_handles_every_memory_and_previous_boundary(self):
        for m, phase in ((311, 4), (1003, 10), (3003, 26), (5003, 50)):
            r = 2*m//3
            self.assertTrue(early_killer_interval(m, phase, 0, 0, r))
            self.assertTrue(early_killer_interval(m, phase, 1, 1, 2*m-r))
            radius = memory_bounds(phase)['all_raw_paths']
            for s in range(-radius, radius+1, 2):
                heights = {h for h in range(-9, 10, 2)
                           if -1 <= r+(s+h*m)//2 <= 2*m+1}
                self.assertEqual(heights, {-1, 1})
                self.assertTrue(three_a_killer(m, r, s)['applies'])

    def test_scope_and_input_guards(self):
        self.assertFalse(early_killer_interval(443, 26, 0, 0, 301))
        self.assertFalse(early_killer_interval(1003, 11, 0, 0, 668))
        self.assertFalse(early_killer_interval(1003, 10, 0, 1, 668))
        self.assertFalse(early_killer_interval(1003, 10, 0, 0, 50))
        for phase in (True, 1, 2.5):
            with self.assertRaises(ValueError):
                memory_bounds(phase)
        for args in ((2, 0, 1, 0, 2, -3, 0, 0),
                     (2, 0, 1, 0, 1, -2, 0, 0),
                     (2, 0, 1, 0, 1, -3, 2, 0),
                     (2, 0, 1, 0, 1, -3, 0, 2)):
            with self.assertRaises(ValueError):
                lift_step(*args)

    def test_limiting_four_cycle_is_only_a_formal_obstruction(self):
        cycle = ((0, Fraction(16, 15), {-1, 1}),
                 (1, Fraction(28, 15), {-3, -1}),
                 (0, Fraction(4, 15), {1, 3}),
                 (1, Fraction(22, 15), {-1, 1}))
        for current, following in zip(cycle, cycle[1:]+cycle[:1]):
            parity, u, heights = current
            next_parity, target_u, target_heights = following
            d = int(u)
            self.assertEqual(next_parity, 1-parity)
            self.assertEqual(target_u, 2*(1+d)-2*u)
            K = 1-3*d if parity == 0 else d-1
            image = {2*K+2*bit-h for bit in (0, 1) for h in heights
                     if 0 < target_u+Fraction(2*K+2*bit-h, 2) < 2}
            self.assertEqual(image, target_heights)


if __name__ == '__main__':
    unittest.main()
