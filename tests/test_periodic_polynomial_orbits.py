import unittest
from fractions import Fraction as F
from random import Random

from lychrelf.periodic_polynomial_orbits import (
    explore_periodic_polynomial, reverse_periodic_polynomial,
)
from lychrelf.polynomial_orbits import reverse_polynomial
from lychrelf.one_run_boundaries import reverse_one_run_coefficients


def evaluate(coefficients, q):
    value = F(0)
    for coefficient in coefficients:
        value = value*q+F(coefficient)
    assert value.denominator == 1
    return int(value)


def integer_reverse(value, base):
    answer = 0
    while value:
        value, digit = divmod(value, base)
        answer = answer*base+digit
    return answer


class PeriodicPolynomialTests(unittest.TestCase):
    def test_independent_rational_polynomial_scalar_reversals(self):
        random = Random(20261019)
        for base in range(2, 11):
            for width in (1, 2, 3):
                block_base = base**width
                for degree in range(1, 5):
                    coefficients = [F(random.randint(1, 4*block_base), block_base-1)]
                    coefficients += [F(random.randint(-4*block_base, 4*block_base), block_base-1)
                                     for _ in range(degree-1)]
                    coefficients += [F(random.randint(-9, 9))-sum(coefficients)]
                    result = reverse_periodic_polynomial(base, coefficients, word_width=width)
                    for k in range(result["minimum_parameter"], result["minimum_parameter"]+3):
                        q = block_base**k
                        value = evaluate(result["normalized_coefficients"], q)
                        self.assertGreater(value, 0)
                        self.assertEqual(evaluate(result["reverse_coefficients"], q),
                                         integer_reverse(value, base))

    def test_unequal_word_reversal_and_zero_padded_words(self):
        result = reverse_periodic_polynomial(10, (1, F(12,99), F(-12,99)), word_width=2)
        self.assertEqual(result["reverse_coefficients"], ["70/33", "-70/33", "1"])
        result = reverse_periodic_polynomial(10, (1, F(1,99), F(-1,99)), word_width=2)
        self.assertEqual(result["reverse_coefficients"], ["100/99", "-100/99", "1"])

    def test_integral_specialization_and_one_run_specialization(self):
        for base in range(2, 10):
            for coefficients in ((2,-3,0), (3,2,-5,2), (2,0,-1,0,-2)):
                old = reverse_polynomial(base, coefficients)
                new = reverse_periodic_polynomial(base, coefficients)
                self.assertEqual(old["parameter_origin_shift"], new["parameter_origin_shift"])
                self.assertEqual(old["reverse_coefficients"], new["reverse_coefficients"])
            for numerator in range(1, base+2):
                a = F(numerator, base-1)
                c = 2-a
                old = reverse_one_run_coefficients(base, a, c)
                new = reverse_periodic_polynomial(base, (a,c))
                shift = new["parameter_origin_shift"]
                expected = [F(old["reverse_coefficients"][0])*base**shift,
                            F(old["reverse_coefficients"][1])]
                self.assertEqual(list(map(F,new["reverse_coefficients"])), expected)

    def test_supported_origin_shifts_and_invalid_parameter_classes(self):
        coefficients = (F(1,18), F(1,3), F(-8,9))
        result = reverse_periodic_polynomial(10, coefficients)
        self.assertGreater(result["parameter_origin_shift"], 0)
        for k in range(result["minimum_parameter"],result["minimum_parameter"]+3):
            q=10**k
            self.assertEqual(evaluate(result["reverse_coefficients"],q),
                             integer_reverse(evaluate(result["normalized_coefficients"],q),10))
        for coefficients, width in (((1,F(1,7),F(-1,7)),1),
                                    ((1,F(1,3),0),1),
                                    ((1,F(1,2)),1)):
            with self.assertRaises(ValueError):
                reverse_periodic_polynomial(10,coefficients,word_width=width)

    def test_cycle_and_finite_prefix_statuses(self):
        result=explore_periodic_polynomial(2,(12,-3,0),max_steps=8)
        self.assertEqual(result["status"],"verified_periodic_polynomial_family")
        self.assertEqual(result["cycle"]["period"],4)
        self.assertEqual(explore_periodic_polynomial(2,(12,-3,0),max_steps=1)["status"],
                         "no_return_within_limit")
        result=explore_periodic_polynomial(10,(F(1,3),F(-1,3)),max_steps=1)
        self.assertEqual(result["status"],"identically_palindromic_phase")


if __name__ == "__main__":
    unittest.main()
