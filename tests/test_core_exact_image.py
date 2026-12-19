"""Exact preimage multiplicities and a strict normalized-image obstruction."""

from collections import Counter
import unittest

from lychrelf.core_exact_image import (
    core_preimage_count, padding_saturated_core_image,
)
from lychrelf.core_image_language import incremented_reverse_add_preimage_count


def reverse_fixed(value, base, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = base*result+digit
    return result


class ExactCoreImageTests(unittest.TestCase):
    def test_counts_match_every_small_exact_predecessor(self):
        for base in range(2, 8):
            for width in range(1, 5):
                counts = Counter()
                for value in range(base**(width-1)):
                    z = value+base*reverse_fixed(value, base, width-1)+base-1-base**(width-1)
                    if 0 <= z < base**width:
                        target = z+1+reverse_fixed(z, base, width)
                        if target < base**width:
                            counts[target] += 1
                for target in range(base**width):
                    self.assertEqual(core_preimage_count(target, base, width), counts[target])

    def test_h_image_need_not_have_any_normalized_core_predecessor(self):
        for base in range(2, 80, 2):
            value = base**3+base**2+1  # The fixed-width word 001101.
            self.assertEqual(incremented_reverse_add_preimage_count(value, base, 6), 2)
            self.assertFalse(padding_saturated_core_image(value, base, 6))

    def test_padding_saturation_and_positive_return_cores(self):
        for base, width, value in ((2, 2, 1), (2, 3, 5), (2, 5, 11),
                                   (2, 8, 115), (26, 3, 4427), (26, 4, 239707)):
            self.assertTrue(padding_saturated_core_image(value, base, width))
            padded, size = value, width
            for _ in range(3):
                padded = (base-1)*base**(size+1)+base*padded
                size += 2
            self.assertGreater(core_preimage_count(padded, base, size), 0)


if __name__ == "__main__":
    unittest.main()
