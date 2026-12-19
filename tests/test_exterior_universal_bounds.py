"""Independent arithmetic and boundary cases for universal growth bounds."""

from fractions import Fraction
import unittest

from lychrelf.exterior_universal_bounds import (
    endpoint_potentials, scalar_endpoint_step, universal_endpoint_bounds,
)


class UniversalExteriorTests(unittest.TestCase):
    def test_actual_three_digit_additions_obey_scalar_step_and_potentials(self):
        for base in range(2, 17):
            bounds = universal_endpoint_bounds(base)
            for high in range(1, base):
                for middle in range(base):
                    for low in range(base):
                        original = high*base**2+middle*base+low
                        reverse = low*base**2+middle*base+high
                        number = original+reverse
                        high_carry = (2*middle+(low+high)//base)//base
                        predicted, overflow = scalar_endpoint_step(base, low+high, high_carry)
                        next_high = number//base**(2+overflow)
                        self.assertEqual(predicted, number % base+next_high)
                        before = endpoint_potentials(base, low+high)
                        after = endpoint_potentials(base, predicted)
                        for i, key in enumerate(("lower_inequality", "upper_inequality")):
                            row = bounds[key]
                            self.assertGreaterEqual(row["growth_coefficient"]*overflow
                                                    +row["period_coefficient"]+before[i]-after[i], 0)

    def test_tight_walks_across_binary_length_thresholds(self):
        for base in [2, 3, 4, 5, 6, 10, 1286, 2**127-1, 2**127, 2**127+1]:
            bounds = universal_endpoint_bounds(base)
            for key, rate in (("lower_tight_walk", "minimum_growth_rate"),
                              ("upper_tight_walk", "maximum_growth_rate")):
                walk = bounds[key]
                self.assertEqual(walk["states"][0], walk["states"][-1])
                self.assertEqual(Fraction(walk["growth"], walk["period"]), Fraction(bounds[rate]))
                for i, carry in enumerate(walk["high_carries"]):
                    low, high = walk["states"][i]
                    total = low+high
                    overflow = (total+carry)//base
                    self.assertEqual(walk["states"][i+1],
                                     (total % base, 1 if overflow else total+carry))

    def test_invalid_domains_are_rejected(self):
        for base in (True, 1, 2.0):
            with self.assertRaises(ValueError):
                universal_endpoint_bounds(base)
        for digit_sum, carry in ((0, 0), (11, 0), (1, True), (1, 0.0), (1, 2)):
            with self.assertRaises(ValueError):
                scalar_endpoint_step(6, digit_sum, carry)


if __name__ == "__main__":
    unittest.main()
