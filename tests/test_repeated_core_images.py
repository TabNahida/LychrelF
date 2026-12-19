"""Repeated normalized images, strict losses, and incomplete-closure guards."""

import unittest

from lychrelf.repeated_core_images import (
    ExactCoreImageLanguage, NextCoreImageLanguage, language_contains,
)


class RepeatedCoreImageTests(unittest.TestCase):
    def test_even_two_image_padding_graph_and_width_two_classification(self):
        for base in range(4, 42, 2):
            language = NextCoreImageLanguage(ExactCoreImageLanguage(base))
            self.assertTrue(language.complete)
            self.assertEqual(len(language.padding_depths), 5)
            self.assertEqual(sum(map(len, language.padding_edges.values())), 8)
            self.assertEqual(language.padding_bound, 3)
            for digit in range(1, base):
                self.assertEqual(language_contains(language, (digit-1)*base+digit, 2),
                                 digit % 4 != 0)
            witness = base**3+3*base**2+2*base+1  # Fixed digit word 1321.
            self.assertTrue(language_contains(language.predecessor, witness, 4))
            self.assertFalse(language_contains(language, witness, 4))

    def test_binary_exception_and_known_recurrent_positive_controls(self):
        for base, controls in ((2, ((2, 1), (3, 5), (4, 1), (5, 11), (7, 17), (8, 115))),
                               (26, ((3, 4427), (4, 239707)))):
            language = NextCoreImageLanguage(ExactCoreImageLanguage(base))
            if base == 2:
                self.assertEqual(len(language.padding_depths), 17)
                self.assertEqual(language.padding_bound, 7)
            for width, value in controls:
                self.assertTrue(language_contains(language, value, width))

    def test_complete_third_image_is_strict_and_incomplete_closure_cannot_decide(self):
        second = NextCoreImageLanguage(ExactCoreImageLanguage(20))
        third = NextCoreImageLanguage(second)
        self.assertTrue(third.complete)
        self.assertTrue(language_contains(second, 1, 2))
        self.assertFalse(language_contains(third, 1, 2))
        capped = NextCoreImageLanguage(second, max_padding_states=1)
        self.assertFalse(capped.complete)
        self.assertIsNone(capped.padding_bound)
        with self.assertRaises(RuntimeError):
            language_contains(capped, 1, 2)
        with self.assertRaises(ValueError):
            NextCoreImageLanguage(capped)


if __name__ == "__main__":
    unittest.main()
