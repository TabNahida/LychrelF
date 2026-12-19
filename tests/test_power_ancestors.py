"""Independent arrival-time, width and corrupted-output checks."""
from collections import Counter
from itertools import product
import subprocess
import unittest

from scripts.native import executable
from scripts import verify_power_ancestors as power


class ExactEntrances(unittest.TestCase):
    def test_small_literal_ancestors(self):
        for b, total in ((2, 5), (4, 51), (8, 463)):
            hits = power.direct(b)
            self.assertEqual((min(hits), len(hits), max(hits.values())),
                             (b**4+b**3-2, total, b.bit_length()))
            self.assertEqual(Counter(hits.values())[b.bit_length()], 2)
            for n, depth in hits.items():
                if depth:
                    ds = power.digits(b, n)
                    key = len(ds), *(ds[i]+ds[-1-i] for i in range(3))
                    self.assertEqual(power.classes(b)[key], depth)

    def test_all_splittings_close_in_16(self):
        b = 16
        hits = {power.goal(b): 0}
        for key, depth in power.classes(b).items():
            for pairs in product(*power.splits(b, key)):
                n = power.combine(b, key[0], pairs)
                self.assertNotIn(n, hits)
                hits[n] = depth
        self.assertEqual(len(hits), 3911)
        for n, depth in hits.items():
            ds = power.digits(b, n)
            self.assertNotEqual(ds, ds[::-1])
            if depth:
                self.assertEqual(hits[n+power.number(b, ds[::-1])], depth-1)

    def test_width_large_powers(self):
        for m in (1, 2, 3, 4, 8, 13, 17, 32, 65):
            b = 2**m
            power.trajectory(b, b**4+b**3-2, 2)
            self.assertEqual(len(power.classes(b)), m+1)
        for b in (0, 1, 3, 15, 257):
            with self.assertRaises(ValueError):
                power.classes(b)

    def test_native_result_and_mutations(self):
        with executable("power_ancestors") as exe:
            out = subprocess.check_output([exe], input="4\n", text=True)
            self.assertEqual(power.verify(4, out)["by_depth"], [1, 36, 12, 2])
            for base in ("1", "9", "512", "invalid"):
                self.assertNotEqual(subprocess.run([exe], input=base+"\n",
                                                    capture_output=True, text=True).returncode, 0)
            for bad in (out.replace(" 318\n", " 319\n"),
                        out.replace(" 12 318", " 13 318"),
                        out.replace(" 2 12 318", " 3 12 318"),
                        out.replace("W 4 42", "W 4 41"),
                        out+"H 5 3 3 6 2 12 318\n",
                        out[:out.index("W 6")],
                        out.replace("B 4 5040", "B 4 5041")):
                with self.assertRaises(ValueError):
                    power.verify(4, bad)

    def test_decimal_first_palindromes(self):
        hits = power.direct(10)
        self.assertEqual((len(hits), min(hits), hits[27972]), (921, 10998, 3))
        self.assertEqual(Counter(hits.values()), {0: 1, 1: 810, 2: 90, 3: 20})
        for n, t in hits.items():
            x = n
            for d in range(14):
                if str(x) == str(x)[::-1]:
                    break
                x += int(str(x)[::-1])
            self.assertEqual((x, d), (27972, 0) if n == 27972 else (4964444694, 10+t))
