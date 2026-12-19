"""Compare the folded preimage count with whole-integer arithmetic."""

from collections import Counter
import unittest

from lychrelf.core_image_language import incremented_reverse_add_preimage_count


def reverse_fixed(value, base, width):
    digits = []
    for _ in range(width):
        digits.append(value % base)
        value //= base
    result = 0
    for digit in digits:
        result = result * base + digit
    return result


class CoreImageLanguageTests(unittest.TestCase):
    def test_every_small_preimage_multiplicity(self):
        for base in range(2, 7):
            for width in range(5):
                bound = base**width
                expected = Counter()
                for preimage in range(bound):
                    value = preimage + reverse_fixed(preimage, base, width) + 1
                    if value < bound:
                        expected[value] += 1
                for value in range(bound):
                    self.assertEqual(
                        incremented_reverse_add_preimage_count(value, base, width),
                        expected[value], (base, width, value))

    def test_known_normalized_return_members_include_leading_zero_cores(self):
        for base, width, value in (
                (2, 2, 1), (2, 3, 5), (2, 4, 1), (2, 5, 11),
                (2, 7, 17), (2, 8, 115), (26, 3, 4427), (26, 4, 239707)):
            self.assertGreater(incremented_reverse_add_preimage_count(value, base, width), 0)
        self.assertEqual(incremented_reverse_add_preimage_count(0, 26, 0), 0)


if __name__ == "__main__":
    unittest.main()
