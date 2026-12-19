"""Check transcription and finite trajectories of the published examples."""

import unittest

from lychrelf.core import digits_from_int, format_digits, is_palindrome, reverse_add
from lychrelf.examples import KNOWN_EXAMPLES, parse_seed
from lychrelf.patterns import find_affine_cycle


class KnownExamplesTests(unittest.TestCase):
    def test_published_next_cycle(self):
        expected = {
            4: "103320200023" + "22222" + "302333113230",
            11: (
                "1246277" + "AA"
                + "A170352495681825A5026571A506181864A5143171"
                + "00" + "0872542"
            ),
            17: (
                "10023AB83E3B983CFGEC556G4G010" + "000"
                + "0FGCG10FG505GF020CGF" + "GGG"
                + "GG11G4F655DDGGB299B3D38BB320G"
            ),
            26: "1N5ELA6C" + "PPP" + "P6E7" + "000" + "0D59ME5N",
        }
        for base, example in KNOWN_EXAMPLES.items():
            with self.subTest(base=base):
                digits = digits_from_int(parse_seed(example["digits"], base), base)
                self.assertEqual(format_digits(digits, base), example["digits"])
                for _ in range(example["expected_period"]):
                    self.assertFalse(is_palindrome(digits))
                    digits = reverse_add(digits, base).result
                self.assertFalse(is_palindrome(digits))
                self.assertEqual(format_digits(digits, base), expected[base])

    def test_finite_pattern_recovery(self):
        for base, example in KNOWN_EXAMPLES.items():
            with self.subTest(base=base):
                states = [digits_from_int(parse_seed(example["digits"], base), base)]
                for _ in range(72):
                    states.append(reverse_add(states[-1], base).result)
                self.assertFalse(any(is_palindrome(state) for state in states))
                pattern = find_affine_cycle(states, max_period=6, max_start=0)
                self.assertIsNotNone(pattern)
                self.assertEqual(pattern["status"], "empirical_pattern")
                self.assertEqual(pattern["period"], example["expected_period"])
                self.assertEqual(pattern["start_step"], 0)
                self.assertEqual(pattern["checked_through_step"], 72)

    def test_case_insensitive_ascii_and_zero(self):
        self.assertEqual(parse_seed("0", 2), 0)
        self.assertEqual(parse_seed("a", 11), 10)
        self.assertEqual(parse_seed("G", 17), 16)
        self.assertEqual(parse_seed("l", 26), 21)
        self.assertEqual(parse_seed("P", 26), 25)
        self.assertEqual(parse_seed("z", 36), 35)
        for base, example in KNOWN_EXAMPLES.items():
            self.assertEqual(
                parse_seed(example["digits"], base),
                parse_seed(example["digits"].lower(), base),
            )

    def test_invalid_numerals(self):
        for text, base in (
            ("", 2), ("00", 2), ("01", 2), ("2", 2), ("A", 10),
            ("G", 16), ("Q", 26), ("-1", 10), ("+1", 10),
            (" 1", 10), ("1 ", 10), ("1_0", 10), ("0x1", 16),
            ("١", 10), ("１", 10),
        ):
            with self.subTest(text=text, base=base):
                with self.assertRaises(ValueError):
                    parse_seed(text, base)
        for base in (0, 1, 37):
            with self.assertRaises(ValueError):
                parse_seed("1", base)
        for base in (True, 2.0, "2"):
            with self.assertRaises(TypeError):
                parse_seed("1", base)
        with self.assertRaises(TypeError):
            parse_seed(1, 2)


if __name__ == "__main__":
    unittest.main()
