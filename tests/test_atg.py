"""Small literal tests of the tensor ranks and numerical checkers."""
from itertools import product
import json
from math import prod
import unittest

from lychrelf.neutral_tree import counts, moves, unrank
from scripts import verify_atg_strips as strips, verify_atg_entropy as entropy
from scripts import verify_orbit_tensor as tensor, verify_orbit_entropy as orbit


class TensorTests(unittest.TestCase):
    def test_all_small_sums(self):
        for m, length in ((1, 6), (2, 4), (3, 2)):
            stats = strips.exhaustive(m, length)
            self.assertEqual(stats["ranks"], list(reversed(stats["ranks"])))
            self.assertEqual(stats["tested"], ((2 << m)-1)**length)
            self.assertGreater(stats["accepted"], 0)

    def test_weighted_count_matches_ordered_pairs(self):
        for m, length in ((1, 4), (2, 3), (3, 2)):
            base = 2**m
            total = 0
            for sums in product(range(2*base-1), repeat=length):
                ok = strips.accepted(m, sums)
                self.assertEqual(ok, strips.accepted(m, sums, True))
                if ok:
                    total += prod(base-abs(base-1-q) for q in sums)
            self.assertEqual(total, counts(base, length)[-1])
            self.assertEqual(len({unrank(base, length, k) for k in range(total)}), total)
            with self.assertRaises(IndexError):
                unrank(base, length, total)

    def test_masks_unique_both_ways(self):
        for m in range(1, 6):
            base = 1 << m
            for source in product(range(base), repeat=2):
                row = list(moves(base, m, source))
                self.assertEqual(len(row), len({q for _, q, _ in row}))
                for target, q, n in row:
                    self.assertIn((source, q, n), moves(base, m, target, backwards=True))

    def test_sharp_rank_threshold(self):
        for m in range(1, 12):
            self.assertEqual(strips.predicted_rank(m, 3*m, 3*m), 4**m)
            self.assertEqual(strips.predicted_rank(m, 3*m-1, 3*m), 4**m-1)
            self.assertEqual(sum(strips.expected(m).values()), 4**m)
            self.assertEqual(strips.predicted_rank(m, 0, 7*m), 1)

    def test_numerical_checks_use_full_spectrum(self):
        a = [[0.5, 0.25], [0.25, 0.5]]
        orbit.verify_spectrum(a, [0.25, 0.75])
        with self.assertRaisesRegex(ValueError, "Sturm"):
            orbit.verify_spectrum(a, [0.5, 0.5])
        with self.assertRaisesRegex(ValueError, "spectrum mass"):
            orbit.verify_spectrum(a, [0.25, 0.74])

    def test_entropy_ranges_and_exact_rectangles(self):
        data = json.loads(orbit.REPORT.read_text())
        self.assertFalse(data["certified_numerical_intervals"])
        sharp = []
        for row in data["rows"]:
            values = [row[p+"_microbits"] for p in ("common", "mutual", "spectral", "partition")]
            self.assertEqual(values, sorted(values))
            if row["rectangles"] == row["components"]:
                self.assertEqual(len(set(values)), 1)
                sharp.append((row["base"], row["strip_period"]))
        self.assertEqual(sharp, [(9, 5), (11, 6)])
        for m in (1, 2, 3):
            rho, h, _, _, _ = entropy.exact_model(m)
            self.assertGreater(rho, 1)
            self.assertTrue(m < h < 2*m)

    def test_support_ambiguity_rejected(self):
        g = [[(0, 4), (1, 7)], [(0, 4)]]
        with self.assertRaisesRegex(ValueError, "ambiguous support"):
            tensor.forward(g, (0, 1))
        self.assertEqual(tensor.forward(g, (0, 1), 7), [(1,)])
