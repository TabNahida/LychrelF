"""Finite-state coding controls and exact free-alphabet obstructions."""

import unittest

from lychrelf.branch_core_codec import BranchCoreCode, BranchCoreCodec


SEEDS = {
    50: (13, 2, 20, 12, 20, 2, 13),
    98: (24, 6, 63, 30, 5, 58, 41, 40, 57, 6, 30, 62, 6, 25),
    1286: (322, 722, 20, 528, 20, 722, 322),
}


class BranchCoreCodecTests(unittest.TestCase):
    def test_minimum_seeds_and_known_codes(self):
        for base, seed in SEEDS.items():
            codec = BranchCoreCodec(base)
            expected = BranchCoreCode(1, (1, 1) if base == 98 else (0,), 0)
            self.assertEqual(codec.decode(seed), expected)
            self.assertEqual(codec.encode(expected), seed)

    def test_asymmetric_padding_and_damaged_digits_are_rejected(self):
        for base, seed in SEEDS.items():
            codec = BranchCoreCodec(base)
            for word in ((base-1,)+seed, seed+(0,), seed[:-1]+(seed[-1]-1,)):
                with self.assertRaises(ValueError):
                    codec.decode(word)
            padded = (base-1,)+seed+(0,)
            self.assertEqual(codec.encode(codec.decode(padded)), padded)

    def test_deep_legal_code_without_recursive_parser(self):
        for base, seed in SEEDS.items():
            codec = BranchCoreCodec(base)
            word = (base-1,)*1100+seed+(0,)*1100
            code = codec.decode(word)
            self.assertGreater(len(code.steps), 1000)
            self.assertEqual(codec.encode(code), word)

    def test_invalid_state_dependent_choices(self):
        codec = BranchCoreCodec(1286)
        for code in (None, BranchCoreCode(True, (), 0), BranchCoreCode(-1, (), 0),
                     BranchCoreCode(1, (100,), 0), BranchCoreCode(1, (), 0),
                     BranchCoreCode(1, (0,), -1), BranchCoreCode(1, None, 0)):
            with self.assertRaises(ValueError):
                codec.encode(code)
        for digits in (None, (), (True,), (-1,), (1286,), (1, 2, 3)):
            with self.assertRaises(ValueError):
                codec.decode(digits)

    def test_first_free_word_contradictions(self):
        for base, width, actual, forced in ((50, 18, 2, 3), (98, 37, 2, 3), (1286, 34, 13, 14)):
            codec = BranchCoreCodec(base)
            row = codec.record["free_word_obstruction"]
            self.assertEqual(codec.counts(width)[width], actual)
            self.assertEqual((row["contradiction_width"], row["actual_count"], row["forced_free_word_count"]),
                             (width, actual, forced))


if __name__ == "__main__":
    unittest.main()
