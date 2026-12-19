"""Compare spatial interfaces with independent literal carry calculations."""
from itertools import product
import unittest

from lychrelf.center_carry_summary import (
    digit_summary, empty_summary, exterior_q, summary_from_digits,
    summary_from_radial, wrap_summary,
)


def add_reverse(digits, base, carry):
    result = []
    for low, high in zip(digits, reversed(digits)):
        carry, digit = divmod(low+high+carry, base)
        result.append(digit)
    return result, carry


def literal_summary(digits, base):
    result = []
    for alpha in (0, 1):
        first, epsilon = add_reverse(digits, base, alpha)
        result.extend((epsilon, add_reverse(first, base, 0)[1],
                       add_reverse(first, base, 1)[1]))
    return tuple(result)


class CenterCarrySummaryTests(unittest.TestCase):
    def test_all_small_words_and_every_cut(self):
        for base in (2, 3, 4, 5):
            for width in range(7):
                for digits in product(range(base), repeat=width):
                    self.assertEqual(summary_from_digits(digits, base), literal_summary(digits, base))
                    first, overflow = add_reverse(digits, base, 0)
                    second, carry = add_reverse(first, base, 1)
                    actual = second+[carry]
                    for radius in range(width//2+1):
                        pairs = tuple(digits[j]+digits[-1-j] for j in range(radius))
                        center = digits[radius:width-radius]
                        result = exterior_q(pairs, summary_from_digits(center, base), base)
                        self.assertEqual(result.defined, not overflow)
                        if not overflow:
                            self.assertEqual(result.output_pairs,
                                             tuple(actual[j]+actual[-1-j] for j in range(radius)))
                            self.assertEqual(result.low_digits, tuple(second[:radius]))
                            self.assertEqual(result.high_digits,
                                             tuple(second[width-1-j] for j in range(radius)))
                            self.assertEqual(result.final_carry, carry)

    def test_all_splits_same_summary(self):
        for base in (3, 5, 19):
            for digit in (0, base//2, base-1):
                center = digit_summary(digit, base)
                for a in range(2*base-1):
                    target = wrap_summary(a, center, base)
                    for low in range(max(0, a-base+1), min(a, base-1)+1):
                        self.assertEqual(target, literal_summary((low, digit, a-low), base))

    def test_neutral_chains_resolved(self):
        for base in (3, 5, 19, 147, 515):
            for radius in (1, 2, 5, 50):
                for center in ((), (0,), (base//2,), (base-1, base-1)):
                    digits = (0,)*radius+center+(base-1,)*radius
                    summary = summary_from_digits(center, base)
                    result = exterior_q((base-1,)*radius, summary, base)
                    first, overflow = add_reverse(digits, base, 0)
                    self.assertEqual(result.defined, not overflow)
                    if result.defined:
                        second, carry = add_reverse(first, base, 1)
                        actual = second+[carry]
                        self.assertEqual(result.output_pairs,
                                         tuple(actual[j]+actual[-1-j] for j in range(radius)))

    def test_empty_and_even_width_reconstruction(self):
        self.assertEqual(summary_from_digits((), 3), empty_summary())
        for base in (2, 3, 4, 19, 515):
            for pairs in ((0,), (0, base-1, 0), (base-1, 0), (base, 0)):
                low = tuple(min(a, base-1) for a in pairs)
                high = tuple(a-d for a, d in zip(pairs, low))
                digits = low+high[::-1]
                result = exterior_q(pairs, empty_summary(), base)
                first, overflow = add_reverse(digits, base, 0)
                self.assertEqual(result.defined, not overflow)
                if result.defined:
                    second, carry = add_reverse(first, base, 1)
                    self.assertEqual(result.low_digits+result.high_digits[::-1]+(result.final_carry,),
                                     tuple(second)+(carry,))

    def test_spatial_summary_is_not_a_temporal_state(self):
        for t in (1, 2, 9, 32, 1000, 10**30):
            base = 16*t+3
            self.assertEqual(digit_summary(0, base), digit_summary(2*t, base))
            outputs = []
            for digit in (0, 2*t):
                first, overflow = add_reverse((digit,), base, 0)
                self.assertFalse(overflow)
                second, carry = add_reverse(first, base, 1)
                outputs.append(summary_from_digits(second+[carry], base))
            self.assertEqual(outputs, [(0, 0, 0, 0, 0, 0), (0, 0, 1, 0, 1, 1)])

    def test_invalid_inputs(self):
        for call in (
            lambda: summary_from_digits((True,), 3),
            lambda: summary_from_digits((3,), 3),
            lambda: summary_from_digits((), True),
            lambda: summary_from_radial((0, 5), None, 3),
            lambda: summary_from_radial((), -1, 3),
            lambda: wrap_summary(0, (0,)*5, 3),
            lambda: exterior_q((), (True,)*6, 3),
        ):
            with self.assertRaises(ValueError):
                call()


if __name__ == '__main__':
    unittest.main()
