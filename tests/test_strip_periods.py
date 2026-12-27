import json
from itertools import product
from math import gcd, lcm
import unittest

from scripts import strip_periods as s


class TestStripPeriods(unittest.TestCase):
    def test_generated_proof(self):
        text = s.TABLE.read_text()
        data = s.report(text)
        self.assertEqual(data, json.loads(s.REPORT.read_text()))
        self.assertEqual(data["ternary"], dict(anchors=36, branches=38, compatible_pairs=393))
        with self.assertRaises(ValueError):
            s.report(text.replace("apply p.branch", "skip", 1))

    def test_dual_replay(self):
        result = json.loads(s.LEAN.read_text())
        self.assertEqual(result["wrong_proof_rejected_by_both"], s.KEYS[0])
        self.assertEqual(set(result["kernel_replay"]), {"nanoda_bin", "leanchecker"})
        self.assertEqual([line.split()[1] for line in result["statements"]
                          if line.startswith("theorem ")], s.KEYS)

    def test_rotation_and_seam(self):
        for u, v in product(range(2, 18), repeat=2):
            if gcd(u, v) == 1:
                with self.assertRaises(ValueError):
                    s.build(u, v)
                continue
            low, high, start = s.build(u, v)
            self.assertEqual((len(low), len(high)), (u, v))
            for b in (3, 4, 10, 257):
                for m in (1, lcm(u, v), s.threshold(u, v)+1):
                    word, out = s.integer(b, low, high, start, m)
                    self.assertEqual(len(word), 2*m+6)
                    self.assertEqual(out[2:2+m], (high*m)[:m])
                    self.assertEqual(out[::-1][2:2+m], (low*m)[:m])

    def test_small_coprime(self):
        for u, v in ((2, 3), (3, 4), (3, 5)):
            low = [w for w in product(range(3), repeat=u) if s.primitive(w)]
            high = [w for w in product(range(3), repeat=v) if s.primitive(w)]
            for x, y, a, d in product(low, high, range(2), range(2)):
                self.assertIsNone(s.trace(3, x, y, (a, d), s.threshold(u, v)))

    def test_boundary(self):
        low, high = (2, 1, 1), (1, 1, 1, 2, 2)
        self.assertEqual(s.threshold(3, 5), 29)
        self.assertIsNotNone(s.trace(4, low, high, (1, 0), 28))
        for start in product(range(2), repeat=2):
            self.assertIsNone(s.trace(4, low, high, start, 29))
        with self.assertRaises(ValueError):
            s.integer(4, low, high, (1, 0), 28)
        with self.assertRaises(ValueError):
            s.integer(4, low+low, high, (1, 0), 28, cycle=False)

    def test_binary(self):
        low, high, state = (0, 0, 1), (0, 1), (0, 1)
        self.assertEqual(s.trace(2, low, high, state, 6), ((2, 1, 0, 0, 2, 0), state))
        self.assertEqual(len(s.integer(2, low, high, state, 233)[0]), 472)
        with self.assertRaises(ValueError):
            s.integer(2, low, high, (1, 1), 24)


if __name__ == "__main__":
    unittest.main()
