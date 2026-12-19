from collections import Counter
from itertools import product
import unittest

from lychrelf.suffix_band_compression import compress_band


class SuffixBandCompressionTests(unittest.TestCase):
    def test_signed_complementing_pruning_and_multiplicity_match_brute_force(self):
        baseline = (2, 1, 2, -2)
        increments = [(-8, 23), (4, -19), (4, -4), (0, 15), (0, 0), (-4, 4)]
        for low, high in [(-20, 20), (-2, 6), (2, 2), (3, 5), (100, 200)]:
            expected = Counter()
            for bits in product((0, 1), repeat=len(increments)):
                d = baseline[2]+sum(bit*inc[0] for bit, inc in zip(bits, increments))
                e = baseline[3]+sum(bit*inc[1] for bit, inc in zip(bits, increments))
                if low <= d <= high:
                    expected[d, e] += 1
            result = compress_band(baseline, increments, low, high)
            self.assertEqual(result["rows"], [[d, e, n] for (d, e), n in sorted(expected.items())])

    def test_zero_shifts_can_exceed_32_bit_multiplicity_without_field_carry(self):
        result = compress_band((2, 1, 2, -2), [(0, 0)]*40+[(0, 15)], 2, 2)
        self.assertEqual(result["rows"], [[2, -2, 2**40], [2, 13, 2**40]])
        self.assertGreater(result["field_bits"], 41)

    def test_empty_input_and_empty_band_intersection(self):
        self.assertEqual(compress_band((2, 1, 2, -2), [], 2, 2)["rows"], [[2, -2, 1]])
        self.assertEqual(compress_band((2, 1, 2, -2), [], 3, 4)["rows"], [])

    def test_lattice_and_band_contracts(self):
        for changes in ([(1, -1)], [(4, 0)]):
            with self.assertRaises(ValueError):
                compress_band((2, 1, 2, -2), changes, 0, 10)
        with self.assertRaises(ValueError):
            compress_band((2, 1, 2, -2), [], 3, 2)


if __name__ == "__main__":
    unittest.main()
