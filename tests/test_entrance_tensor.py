"""Independent controls on the spectrum, dyadic recursion and error threshold."""
from fractions import Fraction
import json
import subprocess
import unittest

from scripts import verify_entrance_tensor as tensor
from scripts.native import executable


class EntranceTensorTests(unittest.TestCase):
    def test_level_multiplicities_and_power_specialization(self):
        for j in range(1, 21):
            b = 2**j
            copies = tensor.components(b)
            self.assertEqual(len(copies), j)
            self.assertEqual(sum(k*2**n for n, k in copies.items()), b*(b-1))
            self.assertEqual(9*tensor.second_moment(b), 28*b*b-90*b+62+24*j)
            self.assertEqual(3*tensor.mass(b), 4*b*b-6*b+2)
        self.assertEqual(tensor.components(12), {0: 72, 1: 18, 2: 6})

    def test_actual_ancestor_ranks_and_splits(self):
        self.assertEqual(tensor.literal(2), (2, 1))
        self.assertEqual(tensor.literal(4), (12, 2))
        self.assertEqual(tensor.literal(6), (30, 2))
        self.assertEqual(tensor.literal(8), (56, 3))
        self.assertEqual(tensor.literal(10), (90, 2))

    def test_level_one_contains_exact_quadratic_roots(self):
        u = tensor.UNIT
        small, large = tensor.children((u, u))
        self.assertLessEqual((3*u-2*small[1])**2, 5*u*u)
        self.assertGreaterEqual((3*u-2*small[0])**2, 5*u*u)
        self.assertLessEqual((2*large[0]-3*u)**2, 5*u*u)
        self.assertGreaterEqual((2*large[1]-3*u)**2, 5*u*u)
        for x in (small, large):
            self.assertLessEqual(x[1]-x[0], 2)

    def test_native_components_and_invalid_reports(self):
        bases = (2, 4, 12, 256)
        with executable("entrance_tensor", gmp=True) as exe:
            out = subprocess.check_output([exe], input="2 4 12 256\n", text=True)
            self.assertEqual([row["half_error_natural"] for row in tensor.verify(out, bases)],
                             [2, 8, 72, 33557])
            for text in ("1", "9", "4194304", "abc"):
                self.assertNotEqual(subprocess.run([exe], text=True, input=text+"\n",
                                                   capture_output=True).returncode, 0)
        for bad in (out.replace(" 33557 ", " 33556 "), out.replace("G 4 14 22", "G 4 14 23"),
                    out.replace("S 2 2 2 0 0", "S 2 2 2 0 1"),
                    out.replace("S 2 2 2 0 0", "S 2 2 2 1 2"), out+"extra\n"):
            if "S 2 2 2 0 1" in bad:
                # Both intervals still contain zero.
                tensor.verify(bad, bases)
            else:
                with self.assertRaises(ValueError):
                    tensor.verify(bad, bases)

    def test_rational_limit_enclosure(self):
        data = json.loads(tensor.REPORT.read_bytes())
        self.assertEqual(data["limit_interval"], tensor.limit_interval(data["rows"][-1]))
        lo, hi = map(Fraction, data["limit_interval"])
        self.assertLess(hi-lo, Fraction(1, 2**20))
        self.assertLess(Fraction(512792, 10**6), lo)
        self.assertGreater(Fraction(512794, 10**6), hi)
