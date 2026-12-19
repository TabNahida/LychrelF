"""Controls for exact suffix compression and signed recurrence anchors."""

from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import certify_dyadic_four_suffixes as producer
import validate_dyadic_four_suffixes as independent


class FourSuffixProducerTests(unittest.TestCase):
    def test_two_edge_multiplicities_against_original_columns(self):
        for parity in ("odd", "even"):
            expected = Counter()
            for first in independent.FIRST:
                if parity == "odd":
                    terminals = ((c, c, d, d, e, f, g, h)
                                 for c, d, e, f, g, h in product((0, 1), repeat=6))
                else:
                    terminals = ((first[1], first[0], first[3], first[2], e, e, h, h)
                                 for e, h in product((0, 1), repeat=2))
                for final in terminals:
                    expected[independent.direct_form((first, final), parity)] += 1
            meta, rows = producer.compressed_forms(2, parity)
            actual = {tuple(meta["baseline_form"][:2]) + (d, e): count
                      for d, e, count in rows}
            self.assertEqual(actual, expected)
            self.assertEqual(sum(actual.values()), 1024 if parity == "odd" else 64)

    def test_negative_and_positive_anchors_with_unit_derivatives(self):
        examples = {
            -5: ((-781, -446, 342, -2652), -1),
            -4: ((251, -14, -26, -454), -1),
            -3: ((251, -14, -58, -527), -1),
            -2: ((251, -14, -58, -347), -65),
            -1: ((251, -14, -54, -441), 7),
            0: ((251, -14, -46, -314), -625),
            1: ((251, -14, -34, -326), -281),
            2: ((251, -14, -54, 174), -3905),
            3: ((-781, -446, 218, -23), 6575),
            4: ((-781, -446, 462, 2208), -18745),
            6: ((-781, -446, 370, -880), -46025),
        }
        self.assertIn(-4, examples)
        self.assertIn(6, examples)
        for anchor, (form, target) in examples.items():
            pairs = independent.initial_pairs(form)
            initial = tuple(pair[0] for pair in pairs)
            values = independent.extend_pairs(pairs)
            self.assertEqual(values[anchor][0], Fraction(target))
            self.assertEqual(producer.anchors(initial)[target], anchor)
            derivative = sum(k * values[anchor + j][0]
                             for j, k in enumerate((21, 4, -1)))
            self.assertEqual(derivative.denominator, 1)
            self.assertEqual(derivative % 3, 1)


if __name__ == "__main__":
    unittest.main()
