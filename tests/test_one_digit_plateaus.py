"""Fixed-width plateau identities and the certified boundary obstruction."""

import unittest

from lychrelf.one_digit_plateaus import (
    carry_polynomial_rhs, continuation_decision, no_carry_next,
    plateau_step, pump_word,
)
from lychrelf.repeated_core_images import ExactCoreImageLanguage, NextCoreImageLanguage


class OneDigitPlateauTests(unittest.TestCase):
    def test_width_zero_and_critical_equality_exit(self):
        for base in (3, 4, 14):
            single = plateau_step([], base)
            self.assertFalse(single.continues)
            self.assertEqual(single.output_digits, (2, 1))
            self.assertEqual(continuation_decision([0, base-1], base), (False, None))
            self.assertFalse(plateau_step([0, base-1], base).continues)
        with self.assertRaises(ValueError):
            plateau_step([1], 2)

    def test_width_and_carry_polynomial_identity(self):
        for base in (4, 14, 26, 1634):
            word, previous = [2, 0], [0]
            saw_carry = False
            for _ in range(70):
                result = plateau_step(word, base)
                self.assertEqual(len(result.output_digits), len(word)+2)
                if not result.continues:
                    break
                self.assertEqual(carry_polynomial_rhs(word, base, previous, result),
                                 list(result.output_digits[1:]))
                saw_carry |= any(result.first_carries) or any(result.second_carries)
                word, previous = list(result.output_digits[1:]), list(result.second_carries)
            self.assertTrue(saw_carry)
        self.assertEqual(no_carry_next([2, 0], 2), [5, 5, 0])
        self.assertEqual(no_carry_next([5, 5, 0], 3), [11, 20, 11, 0])

    def test_equal_long_boundaries_have_different_plateau_outcomes(self):
        for base in (14, 1634):
            language = NextCoreImageLanguage(ExactCoreImageLanguage(base))
            for repetitions in (0, 1):
                words = [pump_word(base, repetitions, name) for name in ("stay", "exit")]
                boundary = base+3+2*(base+1)*repetitions
                self.assertEqual(words[0][:boundary], words[1][:boundary])
                self.assertEqual(words[0][-boundary:], words[1][-boundary:])
                for word, continuing in zip(words, (True, False)):
                    state = language.initial
                    for i in range(len(word)//2):
                        state = language.step(word[i], word[-1-i], state)
                        self.assertIsNotNone(state)
                    self.assertTrue(language.center(word[len(word)//2], state))
                    self.assertEqual(plateau_step(word[1:], base).continues, continuing)


if __name__ == "__main__":
    unittest.main()
