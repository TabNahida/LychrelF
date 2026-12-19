"""Controls for the convex relaxation used in the five-edge proof."""

from fractions import Fraction
from itertools import product
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))
import certify_dyadic_four_suffixes as old
from lychrelf.suffix_norm_envelopes import (
    affine_zonotope, lattice_interval, positive_norm_envelope, vertical_interval,
)


class SuffixNormEnvelopeTests(unittest.TestCase):
    def test_signed_subset_sums_lie_inside_every_vertical_slice(self):
        base, shifts = (2, -3), [(4, 7), (-8, 3), (0, -5), (4, -2)]
        polygon, _ = affine_zonotope(base, shifts)
        for bits in product((0, 1), repeat=len(shifts)):
            d, e = (base[j]+sum(bit*shift[j] for bit, shift in zip(bits, shifts)) for j in (0, 1))
            low, high = vertical_interval(polygon, d)
            self.assertLessEqual(low, e)
            self.assertLessEqual(e, high)

    def test_fractional_negative_endpoints_and_congruence(self):
        polygon = [(-2, -5), (2, -2), (2, 4), (-2, 1)]
        self.assertEqual(vertical_interval(polygon, -1), (Fraction(-17, 4), Fraction(7, 4)))
        self.assertEqual(lattice_interval(polygon, -1), (-2, 1))
        self.assertEqual(vertical_interval([(3, 4)], 3), (Fraction(4), Fraction(4)))
        with self.assertRaises(ValueError):
            vertical_interval(polygon, 3)

    def test_all_exact_three_edge_positive_forms_obey_envelope(self):
        for parity in ("odd", "even"):
            meta, exact = old.compressed_forms(3, parity)
            form = tuple(meta["baseline_form"])
            envelope = positive_norm_envelope(form, meta["offset_increments"])
            bound = envelope["maximum_base"]
            self.assertEqual(bound, 200 if parity == "odd" else 76)
            for d, e, _ in exact:
                a, b, c = old.norm_polynomial((*form[:2], d, e))
                if a > 0:
                    self.assertGreater(a*(bound+1)**2+b*(bound+1)+c, 0)
                    self.assertGreater(2*a*(bound+1)+b, 0)

    def test_five_edge_bounds_and_all_nonpositive_columns(self):
        for parity in ("odd", "even"):
            form = old.center_numerator(old.word(5, parity, 0), parity)
            increments = []
            for i in range(len(old.variables(5, parity))):
                changed = old.center_numerator(old.word(5, parity, 1 << i), parity)
                increments.append((changed[2]-form[2], changed[3]-form[3]))
            data = positive_norm_envelope(form, increments)
            self.assertEqual(data["maximum_base"], 5580 if parity == "odd" else 2127)
            self.assertEqual(len(data["nonpositive_columns"]), 265 if parity == "odd" else 133)
            self.assertFalse(data["exact_support_claimed"])


if __name__ == "__main__":
    unittest.main()
