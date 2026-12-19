"""Small exhaustive controls for signed support and independent column totals."""

from collections import Counter
from itertools import product
import unittest

from lychrelf.suffix_bitset_support import band_support, column_extrema, iter_support


class BitsetSupportTests(unittest.TestCase):
    def check_case(self, baseline, increments, low, high):
        counts = Counter()
        for selected in product((0, 1), repeat=len(increments)):
            d = baseline[2]+sum(bit*u for bit, (u, _) in zip(selected, increments))
            e = baseline[3]+sum(bit*v for bit, (_, v) in zip(selected, increments))
            if low <= d <= high:
                counts[d, e] += 1
        actual = band_support(baseline, increments, low, high)
        self.assertEqual(list(iter_support(actual['rows'])), sorted(counts))
        columns = Counter()
        for (d, _), count in counts.items():
            columns[d] += count
        self.assertEqual(actual['column_word_counts'], [list(row) for row in sorted(columns.items())])
        self.assertEqual(actual['word_multiplicity'], sum(counts.values()))
        self.assertEqual(actual['support_size'], len(counts))

    def test_signed_colliding_and_vertical_vectors(self):
        vectors = [(4, 11), (-8, -7), (4, 11), (0, -15), (0, 0), (-4, 19)]
        for low, high in ((-12, 14), (-1, 7), (2, 2), (100, 101)):
            self.check_case((2, 1, 2, -2), vectors, low, high)

    def test_empty_and_zero_variable_domains(self):
        for increments in ([], [(0, 0)]*5):
            self.check_case((2, 1, 2, -2), increments, 2, 2)
            self.check_case((2, 1, 2, -2), increments, 3, 9)

    def test_lattice_and_budget_failures_are_explicit(self):
        with self.assertRaises(ValueError):
            band_support((2, 1, 2, -2), [(4, 12)], 0, 10)
        with self.assertRaises(MemoryError):
            band_support((2, 1, 2, -2), [(0, 1500)], 2, 2, byte_cap=1)

    def test_exact_extrema_retain_holes_without_inventing_support(self):
        vectors = [(4, 26), (-8, 8), (0, -30), (4, 11), (0, 0)]
        points = {(2+sum(b*u for b, (u, _) in zip(bits, vectors)),
                   -2+sum(b*v for b, (_, v) in zip(bits, vectors)))
                  for bits in product((0, 1), repeat=len(vectors))}
        expected = [[d, min(e for x, e in points if x == d),
                     max(e for x, e in points if x == d)] for d in sorted({d for d, _ in points})]
        self.assertEqual(column_extrema((2, 1, 2, -2), vectors)['rows'], expected)


if __name__ == '__main__':
    unittest.main()
