"""Sharp binary product, saturated recurrences and strict witnesses."""
from collections import Counter
import json
import unittest

from scripts import binary_peak as bp


class BinaryPeakTests(unittest.TestCase):
    def test_reports(self):
        report = bp.verify()
        self.assertEqual(report, json.loads(bp.REPORT.read_text()))
        log = json.loads(bp.LEAN.read_text())
        self.assertTrue(log["wrong_proof_rejected_by_both"])
        self.assertEqual(log["kernel_replay"], ["leanchecker", "nanoda_bin"])
        for name in bp.KEYS:
            self.assertIn("theorem "+name, "\n".join(log["statements"]))

    def test_optima(self):
        for p in (1, 2):
            for d, best, low, thin in bp.frontier(p, 81):
                if d < 22:
                    continue
                k = (d-11)//2
                self.assertEqual(bp.peak_counts(d, best), {(k, k+1): 2*p})
                self.assertEqual(low[bp.ENTRY], 3)
                if p == 2:
                    self.assertEqual(thin[bp.ENTRY][3, 2], d-11)
                    self.assertEqual(thin[bp.ENTRY][4, 3], d-15)

    def test_count_pairs(self):
        # Check using actual outputs from the independent two-width graph.
        for d in range(17, 20):
            words = tuple(bp.binary_overlap.two_widths.words(2, d))
            counts = Counter()
            for side in (0, 1):
                images = bp.binary_overlap.images(d-side)
                for w in words:
                    y = int("".join(map(str, w)), 2)
                    counts[y, side] = len(images[y])
                del images
            k = (d-11)//2
            self.assertEqual(max(counts[y, 0]*counts[y, 1] for y, _ in counts), 2**(2*k+1))
            self.assertEqual(max(min(counts[y, 0], counts[y, 1]) for y, _ in counts), 2**k)
            x = int(bp.sample(k, 1-d%2), 2)
            self.assertEqual((counts[x, 0], counts[x, 1]), (2**k, 2**(k+1)))

    def test_parameters(self):
        self.assertEqual(len(bp.sample(494, 1)), 1000)
        with self.assertRaises(ValueError):
            bp.sample(2, 0)
        with self.assertRaises(ValueError):
            bp.sample(4, 2)
