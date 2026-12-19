"""Exact opposite-sum quotient and carry-driven constant boundaries."""

import unittest

from lychrelf.one_digit_plateaus import plateau_step
from lychrelf.radial_plateau import (
    entering_high_carry, expand_sums, radial_sums, radial_step, stable_inner_targets,
)


class RadialPlateauTests(unittest.TestCase):
    def test_distinct_words_with_equal_radial_state_have_equal_outputs(self):
        left, right = [1, 2, 0, 3], [2, 1, 1, 2]
        self.assertNotEqual(left, right)
        self.assertEqual(radial_sums(left), radial_sums(right))
        result = radial_step(radial_sums(left), len(left), 8)
        self.assertEqual(result.output_digits, plateau_step(left, 8).output_digits)
        self.assertEqual(result.output_digits, plateau_step(right, 8).output_digits)
        self.assertEqual(result.next_radial, radial_sums(result.output_digits[1:]))

    def test_empty_center_and_critical_drive(self):
        self.assertEqual(radial_step((), 0, 6).output_digits, (2, 1))
        self.assertEqual(expand_sums((4,), 1, 6), (4,))
        with self.assertRaises(ValueError):
            expand_sums((3,), 1, 6)
        self.assertEqual(entering_high_carry((3, 5, 8), 5, 6), (1, 2))
        self.assertEqual(entering_high_carry((3, 5, 4), 5, 6), (0, 2))
        self.assertEqual(entering_high_carry((3, 5), 4, 6), (0, None))

    def test_constant_boundary_can_stay_or_break(self):
        for base in (14, 1634):
            for word, expected in (([base-4, 3, 5, base-3, 1], (base-4, 1)),
                                   ([base-4, 1, 5, base-4, 1], (base-5, 1))):
                result = radial_step(radial_sums(word), len(word), base)
                self.assertTrue(result.continues)
                self.assertEqual((result.output_digits[1], result.output_digits[-1]), expected)
            self.assertEqual(stable_inner_targets(base, 6, 1), (6,))
            self.assertEqual(stable_inner_targets(base, 7, 0), (7,))


if __name__ == "__main__":
    unittest.main()
