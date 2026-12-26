"""Controls for the all-base coprimality obstruction."""
from itertools import product
import json
from math import gcd
import unittest

from scripts import overlap as proof


class OverlapTests(unittest.TestCase):
    def test_export(self):
        obj = json.loads(proof.LEAN.read_text())
        self.assertEqual(obj["source_sha256"], proof.replay.digest(proof.SOURCE))
        report = obj["proof"]
        self.assertEqual(report["wrong_proof_rejected_by_both"], "Overlap.movingAxis")
        self.assertEqual(report["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual([row.split()[1] for row in report["statements"]
                          if row.startswith("theorem ")], proof.KEYS)

    def test_examples(self):
        proof.controls()
        self.assertEqual(proof.flat((0, 0, 1, 1)), [3])
        self.assertEqual(proof.flat((0, 1)), [1])
        self.assertEqual(proof.flat((0, 1, 2, 1)), [2])

    def test_binary_segments_allow_real_additions(self):
        for n in (4, 6, 7):
            images = proof.centered_images(2, n)
            for x in range(2**n):
                y = int(format(x, f"0{n}b")[::-1], 2)
                for c in (0, 1):
                    self.assertIn((x+y+c) % (2**n), images)
            for w in proof.BAD:
                if len(w) == n:
                    self.assertNotIn(int(w[::-1], 2), images)

    def test_all_axes_both_orders(self):
        for r, u in product(range(2, 12), range(1, 10)):
            w = 3*r
            for stride in (w-u, w+u):
                if stride > 0:
                    self.assertEqual(len({(3+stride*k) % r for k in range(r)}),
                                     r//gcd(r, u))
            self.assertEqual(len({(i % u, i % r) for i in range(u*r)}), u*r//gcd(u, r))
