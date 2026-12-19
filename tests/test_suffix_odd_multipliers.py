"""Independent arithmetic controls for exact multiplier-route classification."""

from fractions import Fraction
import unittest

from lychrelf.suffix_odd_multipliers import (
    multiplier_coefficients, multiplier_value, rational_multiplier_roots,
)


def lucas(index):
    previous, current = 0, 1
    for _ in range(index):
        previous, current = current, current-4*previous
    return previous


class OddMultiplierTests(unittest.TestCase):
    def test_multiplication_identity_against_integer_lucas_values(self):
        for multiplier in range(1, 16, 2):
            for index in range(1, 13):
                self.assertEqual(multiplier_value(multiplier, Fraction(lucas(index), 2**index)),
                                 Fraction(lucas(multiplier*index), 2**(multiplier*index)))

    def test_coefficient_divisibilities_behind_denominator_proof(self):
        for multiplier in range(1, 24, 2):
            coefficients = multiplier_coefficients(multiplier)
            self.assertEqual(coefficients[1], multiplier)
            self.assertEqual(coefficients[-1], (-15)**((multiplier-1)//2))
            self.assertTrue(all(value == 0 for value in coefficients[::2]))
            for j in range((multiplier+1)//2):
                self.assertEqual(coefficients[2*j+1] % 15**j, 0)

    def test_seven_edge_nonsplit_roots_are_mod_three_redundant(self):
        rows = sum((rational_multiplier_roots(7, parity) for parity in ("odd", "even")), [])
        self.assertEqual(len(rows), 44)
        nonsplit = [row for row in rows if not row["split"]]
        self.assertEqual(len(nonsplit), 10)
        for row in nonsplit:
            self.assertEqual(row["multiplier"], 3)
            self.assertEqual(row["r"] % 3, 0)
            phase = 18 if row["parity"] == "odd" else 17
            for n in range(row["index_residue"], 60, 3):
                C = (-1 if row["parity"] == "odd" else 1)*lucas(2*n+phase)+64*row["r"]*4**n
                self.assertEqual(C % 3, 0)

    def test_length_eight_limit_and_length_nine_new_possibility(self):
        for length in range(2, 9):
            for parity in ("odd", "even"):
                for row in rational_multiplier_roots(length, parity):
                    self.assertTrue(row["split"] or row["multiplier"] == 3 and row["r"] % 3 == 0)
        for parity, expected in (("odd", {31810, -31810}),
                                 ("even", {15905, -15905})):
            new = [row for row in rational_multiplier_roots(9, parity)
                   if row["multiplier"] == 5 and not row["split"]]
            self.assertEqual({row["r"] for row in new}, expected)


if __name__ == "__main__":
    unittest.main()
