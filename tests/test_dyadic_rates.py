"""Thresholds for the exact two-pair graph and for arbitrary trajectories."""
from fractions import Fraction
import json
import unittest

from scripts import dyadic_rates as rates


class GrowthTests(unittest.TestCase):
    def test_smallest_interval(self):
        half = [b for b in range(64, 128) if rates.price(b) == 13]
        self.assertEqual(half, [109, 126])
        for b in range(64, 128):
            cost = rates.price(b)
            if b < 96 or b in (125, 127):
                self.assertEqual(cost, 14)
            elif b not in half:
                self.assertEqual(cost, 12)
                self.assertIsNone(rates.witness(b))
            self.assertEqual(rates.sharp(b), cost != 12)
        with self.assertRaises(ValueError):
            rates.price(63)

    def test_arbitrary_precision_cycles(self):
        for width in (7, 8, 20, 53, 128, 1024):
            p = 1 << width
            for b in (p//2, p//2+1, 3*p//4-1, p-1, p-3):
                self.assertTrue(rates.sharp(b))
                self.assertEqual(rates.price(b), 2*width)
            for b in (p-2, 7*p//8-3):
                self.assertTrue(rates.sharp(b))
                self.assertEqual(rates.price(b), 2*width-1)
            for b in (3*p//4, 7*p//8, 7*p//8-4, p-4):
                self.assertFalse(rates.sharp(b))

    def test_bad_carry_and_mean(self):
        start, bits = rates.witness(109)
        self.assertEqual(rates.read_cycle(109, start, bits), "0000001000001")
        with self.assertRaises(ValueError):
            rates.read_cycle(109, start, bits[:-1])
        with self.assertRaises(ValueError):
            rates.read_cycle(109, start, "2")
        self.assertEqual(rates.compare(109, Fraction(2, 13)), "1/2")
        for value in (Fraction(1, 7), Fraction(1, 6)):
            with self.assertRaises(ValueError):
                rates.compare(109, value)

    def test_stored_counts_and_proof(self):
        survey = json.loads(rates.REPORT.read_text())
        self.assertEqual([r["width"] for r in survey], [7, 8])
        for r in survey:
            n = 1 << (r["width"]-1)
            self.assertEqual(sum(r["savings"].values()), n)
            self.assertEqual(r["savings"]["0"], n//2+2)
            self.assertEqual(r["savings"]["1/2"], 2)
            self.assertTrue(all(k in ("0", "1/2") or Fraction(k) >= 1 for k in r["savings"]))
        proof = json.loads(rates.LEAN.read_text())
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(proof["wrong_proof_rejected_by_both"], rates.KEYS[0])
        for name in rates.KEYS:
            self.assertTrue(any(line.startswith("theorem "+name+" ") or
                                line == "theorem "+name+" :" for line in proof["statements"]))


if __name__ == "__main__":
    unittest.main()
