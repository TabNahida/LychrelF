"""Small exhaustive controls for changing-lattice Boolean support."""

from itertools import product
import unittest

from lychrelf.suffix_lattice_support import (
    PayloadCapExceeded, expand_bits, merge_canonical_rows, prefix_lattice_support,
)


class PrefixLatticeSupportTests(unittest.TestCase):
    def test_expansion_preserves_holes_for_nonbinary_factors(self):
        for bits in range(256):
            for factor in (1, 2, 3, 4, 7):
                expected = sum(((bits >> i) & 1) << (factor*i) for i in range(8))
                self.assertEqual(expand_bits(bits, factor), expected)

    def test_signed_conditioned_support_matches_all_assignments(self):
        baseline = (2, 1, 2, -2)
        increments = [(4, 11), (-8, -7), (0, 30), (12, -12), (4, 11), (0, 0)]
        for fixed in ({}, {0: 1}, {1: 0, 4: 1}):
            expected = set()
            for choices in product((0, 1), repeat=len(increments)):
                if any(choices[i] != value for i, value in fixed.items()):
                    continue
                d = baseline[2]+sum(t*u for t, (u, _) in zip(choices, increments))
                e = baseline[3]+sum(t*v for t, (_, v) in zip(choices, increments))
                if -2 <= d <= 14:
                    expected.add((d, e))
            for order in ("dyadic", "descending_x", "reverse"):
                for compress in (True, False):
                    data = prefix_lattice_support(baseline, increments, -2, 14,
                                                  fixed=fixed, order=order, compress=compress)
                    actual = {(d, e+15*step*i) for d, e, step, bits in data["rows"]
                              for i in range(bits.bit_length()) if bits >> i & 1}
                    self.assertEqual(actual, expected)

    def test_partition_union_is_not_sum_of_support_counts(self):
        base, inc = (2, 1, 2, -2), [(4, 11), (4, 11), (0, 0)]
        result, total = {}, 0
        for bit in (0, 1):
            part = prefix_lattice_support(base, inc, 2, 10, fixed={0: bit})
            total += part["support_size"]
            merge_canonical_rows(result, part["rows"])
        self.assertEqual(sum(bits.bit_count() for _, bits in result.values()), 3)
        self.assertEqual(total, 4)

    def test_cap_failure_keeps_no_incomplete_success(self):
        with self.assertRaises(PayloadCapExceeded) as caught:
            prefix_lattice_support((2, 1, 2, -2), [(4, 11)], 2, 6, byte_cap=1)
        self.assertEqual(caught.exception.evidence["failed_stage"], 1)
        self.assertFalse(caught.exception.evidence["complete"])

    def test_vertical_zero_and_empty_cases(self):
        data = prefix_lattice_support((2, 1, 2, -2), [(0, 60), (0, 0)], 2, 2)
        self.assertEqual(data["rows"], [[2, -2, 4, 3]])
        self.assertEqual(prefix_lattice_support((2, 1, 2, -2), [(0, 60)], 6, 10)["rows"], [])


if __name__ == "__main__":
    unittest.main()
