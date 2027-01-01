"""Check the exact threshold statement, counts, and concrete predecessor examples."""
from hashlib import sha256
from itertools import product
import json
from math import comb
import re
import unittest

from scripts import decimal_threshold as m


class Threshold(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(m.REPORT.read_text())

    def test_literal(self):
        for span in range(4):
            for q in product((0, 2, 18), repeat=span):
                for odd in (False, True):
                    x, y, z = m.sample(q, odd)
                    self.assertEqual(x+int(str(x)[::-1]), y)
                    self.assertEqual(y+int(str(y)[::-1]), z)
                    self.assertNotEqual(str(y), str(y)[::-1])
                    self.assertEqual(len(str(y)), 6+2*span+odd)
        with self.assertRaises(ValueError):
            m.sample((0, 20), False)

    def test_four(self):
        y = [900119, 901019, 910109, 911009]
        self.assertEqual({x+int(str(x)[::-1]) for x in y}, {1811128})
        seen = {x+int(str(x)[::-1]) for x in range(1, 911010)}
        self.assertEqual(set(y).intersection(seen), {911009})

    def test_counts(self):
        rows = self.data["census"]
        self.assertEqual(sum(t[3] for t in rows), 2186)
        for n, odd, k, t, s, e in rows:
            self.assertIn(odd, [0, 1])
            self.assertEqual(t, 2**(n-k)*comb(n, k))
            self.assertEqual((s, e), (t*4*3**k, t))

    def test_proof(self):
        z = json.loads(m.LEAN.read_text())
        self.assertEqual(z["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(z["wrong_proof_rejected_by_both"], m.KEYS[0])
        self.assertEqual(z["inputs"], {"formal/"+key+".lean":
                         sha256((m.ROOT/"formal"/(key+".lean")).read_bytes()).hexdigest()
                         for key in m.MODULES})
        self.assertEqual(re.findall(r"^theorem ([\w.]+)", "\n".join(z["statements"]), re.M),
                         m.KEYS)

    @unittest.skipUnless(m.prior.ENGINE.with_name("decimal_parents").is_file(), "build decimal_parents")
    def test_native(self):
        self.assertEqual(m.report(), self.data)


if __name__ == "__main__":
    unittest.main()
