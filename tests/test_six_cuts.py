"""Balanced ranks over fields, exceptional coincidences, and exposure to errors."""
from fractions import Fraction
from itertools import product
import json
import subprocess
import unittest

from scripts import verify_six_cuts as cuts
from scripts.native import executable


class SixCuts(unittest.TestCase):
    def test_coincidences_and_controls(self):
        self.assertEqual(cuts.ranks(5), dict(N=89, P=8, Q=8, M=14, I=12))
        self.assertEqual(cuts.ranks(9), dict(N=592, P=17, Q=18, M=29, I=28))
        self.assertEqual(cuts.ranks(11), dict(N=1122, P=16, Q=16, M=33, I=29))
        for b in (63, 64, 65, 2**30-1, 2**30+1, 2**60):
            row = cuts.evaluate(b)
            self.assertLessEqual(2*row["ranks"]["P"], 5*(b-1))
            self.assertGreaterEqual(4*row["relative_half_error_natural_lower"], b*(b-1)**2)
            self.assertGreaterEqual(2*row["relative_half_error_paired_lower"], b-1)

    def test_binary_elimination(self):
        words = list(product(range(2), repeat=6))
        for axes in cuts.CUTS:
            self.assertEqual(cuts.binary_rank(words, axes, 2), 1)
            self.assertEqual(cuts.binary_rank([], axes, 2), 0)
        identity = [(a,b,c,c,b,a) for a,b,c in product(range(2), repeat=3)]
        for axes, kind in zip(cuts.CUTS, cuts.TYPES, strict=True):
            self.assertEqual(cuts.binary_rank(identity, axes, 2), 8 if kind == "N" else 2)

    def test_density_series(self):
        total = Fraction(1, 2)
        for k in range(2, 44):
            for b in (2**k-1, 2**k+1):
                total += cuts.inverse.density(b)/2**(k+1)
        self.assertLess(abs(total-Fraction(3539, 2688)), Fraction(1, 2**40))

    def test_reports_and_bounds(self):
        report = json.loads(cuts.REPORT.read_text())
        self.assertEqual([cuts.evaluate(b) for b in cuts.BASES], report["rows"])
        for b in range(2, 2049):
            row = cuts.evaluate(b)
            self.assertEqual(row["ranks"]["P"], min(row["ranks"].values()))
            self.assertLessEqual(2*row["ranks"]["P"], 5*(b-1))

    def test_literal_and_damaged_table(self):
        built = cuts.ROOT/"build/native"
        with executable("six_cuts", bin_dir=built if (built/"six_cuts").is_file() else None) as binary:
            raw = subprocess.check_output([binary], input="2\n5\n9\n", text=True)
            self.assertEqual(cuts.verify(raw, [2,5,9]), [cuts.evaluate(b) for b in (2,5,9)])
            for corrupted in (raw.replace("2 2 ", "2 0 ", 1), raw+"\n",
                              raw.replace(" 89 ", " 88 ", 1)):
                with self.assertRaises(ValueError):
                    cuts.verify(corrupted, [2,5,9])
            for b in (1, 81):
                result = subprocess.run([binary], input=f"{b}\n", capture_output=True, text=True)
                self.assertNotEqual(result.returncode, 0)
