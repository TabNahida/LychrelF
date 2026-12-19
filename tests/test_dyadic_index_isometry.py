from fractions import Fraction

import unittest

from lychrelf.dyadic_index_isometry import pair_at, numerator_residue, lift_target_index

FORM = (-1, 4, -2, 2)


class IndexIsometryTests(unittest.TestCase):
    def test_signed_exact_anchors_and_rational_negative_values(self):
        self.assertEqual(pair_at(FORM, -2), (0, Fraction(5, 8)))
        self.assertEqual(pair_at(FORM, -1), (-1, -4))
        self.assertEqual(pair_at(FORM, -3)[0], Fraction(1, 16))
        for index in range(-6, 7):
            c = pair_at(FORM, index)[0]
            self.assertEqual(numerator_residue(FORM, index, 5), c.numerator*pow(c.denominator, -1, 243) % 243)


    def test_first_higher_digit_has_positive_slope(self):
        self.assertEqual([numerator_residue(FORM, n, 1) for n in range(3)], [1, 0, 2])
        for n in range(-3, 4):
            for t in (1, 2):
                self.assertEqual((numerator_residue(FORM, n+3*t, 2)-numerator_residue(FORM, n, 2)) % 9, 3*t)


    def test_negative_anchor_lifts_and_rational_unit_sign(self):
        self.assertEqual(lift_target_index(FORM, -1, 36)["rows"][-1]["index_residue"], 3**36-1)
        self.assertEqual(lift_target_index(FORM, 0, 36)["rows"][-1]["index_residue"], 3**36-2)
        self.assertEqual(lift_target_index(FORM, -1, 24, unit=Fraction(-1, 7))["rows"][-1]["index_residue"], 0)
        scaled = tuple(7*x for x in FORM)
        self.assertEqual(lift_target_index(scaled, -1, 24, unit=Fraction(1, 7))["rows"][-1]["index_residue"], 3**24-1)


    def test_invalid_nonunit_scalings_and_precision_are_rejected(self):
        for unit in (0, 3, Fraction(1, 3)):
            with self.assertRaises(ValueError):
                lift_target_index(FORM, 1, 3, unit=unit)
        with self.assertRaises(ValueError):
            lift_target_index((1, 4, -2, 2), 1, 3)
        with self.assertRaises(ValueError):
            lift_target_index(FORM, 1, 0)


if __name__ == "__main__":
    unittest.main()
