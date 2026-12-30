from hashlib import sha256
from itertools import product
import json
from math import gcd
import unittest

from scripts import decimal_synthetic as s


class DecimalSyntheticTest(unittest.TestCase):
    def test_observation(self):
        left, right = s.verify()
        a, b = s.signal.A, s.signal.B
        self.assertEqual(gcd(left[0]-right[0], a*a-b*b), a-b)
        self.assertEqual(gcd(left[1]-right[1], a*a+b*b), 1)
        self.assertEqual(left[0] % (a-b), right[0] % (a-b))

    def test_finite_records(self):
        a, b = s.signal.A, s.signal.B
        labels = [0, 1, 2*b//5, s.signal.score([1]*53)//(5*s.signal.C)]
        for n in range(1, 6):
            seen = [set(), set()]
            for word in product(labels, repeat=n):
                r = 0
                for i, g in enumerate(word):
                    r = a*r+b**i*g
                self.assertLess(2*r, a**n-b**n)
                for i, v in enumerate(s.residues(word, n)):
                    m = a**n + (2*i-1)*b**n
                    self.assertEqual(v*pow(b, n-1, m) % m, r)
                    self.assertNotIn(v, seen[i])
                    seen[i].add(v)

    def test_length_checks(self):
        with self.assertRaises(ValueError):
            s.residues([], 0)
        with self.assertRaises(ValueError):
            s.residues([1], 2)
        with self.assertRaises(ValueError):
            s.labels({"history": "0"*105+"2"})

    def test_formal(self):
        data = json.loads(s.LEAN.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(data["wrong_proof_rejected_by_both"], s.KEYS[0])
        self.assertEqual(set(data["inputs"]), {"formal/"+m+".lean" for m in s.MODULES})
        for key in s.KEYS:
            self.assertTrue(any(line.startswith("theorem "+key+" ") for line in data["statements"]),
                            key)
        for path, digest in data["inputs"].items():
            self.assertEqual(sha256((s.ROOT/path).read_bytes()).hexdigest(), digest, path)
