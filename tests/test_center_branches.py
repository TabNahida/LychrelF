"""Regression checks on the two additional alternating centers."""
import json
import unittest

from scripts import center_branches as branches
from scripts.return_seeds import step


class CenterBranchTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.seeds = branches.read()

    def test_alignment(self):
        report = branches.verify(self.seeds)
        self.assertEqual(report["digits"], 40846)
        self.assertEqual([(row["base"], row["width"], row["orbits"],
                           len(row["first_differences"])) for row in report["alignment"]],
                         [(5954, 7768, 4, 6), (17666, 33078, 2, 1)])

    def test_literal_cycles(self):
        for job, seed in zip(branches.JOBS, self.seeds, strict=True):
            b, _, _, _, w, _ = job
            for k in (0, 1, 11):
                expected = branches.pairs.insert(seed, w, b-1, b, k+2)
                word = branches.pairs.insert(seed, w, b-1, b, k)
                for t in range(8):
                    self.assertNotEqual(word[0], word[-1])
                    self.assertEqual(len(word), len(seed)+2*k+t//2)
                    word = step(b, word)
                self.assertEqual(word, expected)

    def test_untrusted_digits_and_reports(self):
        x, y = self.seeds
        with self.assertRaises(ValueError):
            branches.verify([x, y[:7000]+((y[7000]+1) % 17666,)+y[7001:]])
        data = json.loads(branches.LEAN.read_text())
        self.assertEqual(branches.record(data["modules"]), data)
        for b, *_ in branches.JOBS:
            item = data["modules"][f"Branch{b}"]
            self.assertEqual(item["wrong_proof_rejected_by_both"], f"Catalogue.base{b}")
            self.assertEqual(item["kernel_replay"], ["leanchecker", "nanoda_bin"])
