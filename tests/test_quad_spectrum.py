"""Small direct four-digit cycles and the complete all-base spectrum."""
from itertools import product
import json
from math import gcd
import unittest

from scripts import quad_spectrum as quad


def direct(b):
    n = b-1
    for word in product(range(b), repeat=4):
        d = sum(word)
        if (255*d) % n or d % gcd(n,255) or len(set(word)) == 1:
            continue
        y = word
        for t in range(8):
            q = [digit+y[(3+t//2-i) % 4] for i,digit in enumerate(y)]
            carry = 0
            for num in q*2:
                carry, digit = divmod(num+carry, b)
            out = []
            for num in q:
                carry, digit = divmod(num+carry, b)
                out.append(digit)
            y = tuple(out)
        if y == word:
            yield word


class QuadSpectrumTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(quad.REPORT.read_text())
        cls.rows = list(quad.audit())

    def test_independent_symbolic_derivation(self):
        self.assertEqual(quad.spectrum(self.rows), self.data)

    def test_digits_without_affine_forms(self):
        for b in range(2, 14):
            n = b-1
            expected = sorted(direct(b))
            actual = sorted(quad.trace(r,n) for r in self.rows
                            if n >= r[-2] and (n-r[-2]) % r[-1] == 0)
            self.assertEqual(actual, expected)
            self.assertEqual(quad.possible(b), bool(expected))

    def test_transient_and_power_cases(self):
        for b in (2, 6, 46):
            self.assertFalse(quad.possible(b))
            self.assertTrue(quad.possible(b+845325))
        for b, k in ((2,136), (3,272), (10,544)):
            self.assertTrue(quad.possible(b**k))
            self.assertTrue(quad.powers(b,k))
        self.assertFalse(quad.possible(3**59))
        self.assertTrue(quad.possible(3**60))
        with self.assertRaises(ValueError):
            quad.possible(1)
        with self.assertRaises(ValueError):
            quad.powers(3,0)

    def test_modified_carry_is_detected(self):
        first = next(r for r in self.rows if r[-2] == 9)
        changed = ("f" if first[0][0] != "f" else "0")+first[0][1:]
        with self.assertRaisesRegex(ValueError, "carry"):
            quad.trace((changed, *first[1:]), 9)
