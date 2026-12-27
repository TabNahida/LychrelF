import json
import unittest

from scripts import rim_radix as rim
from scripts.return_seeds import step


class Radix(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(rim.REPORT.read_text())
        cls.r = [tuple(t) for t in cls.data["examples"][0]["counts"]]

    def test_example(self):
        self.assertEqual(rim.equation(self.r, 8), (1950, 78))
        self.assertEqual(rim.recover(self.r, 8), 26)
        self.assertIsNone(rim.identify(2, rim.symbols(self.r)))
        self.assertEqual(rim.identify(2, rim.symbols(self.r+[self.r[-1]])), (26, 10))
        for t in (self.r[:-1], self.r[:7]+self.r[8:], self.r[:-1]+[(0, 4, 0, 0)]):
            with self.assertRaises(ValueError):
                rim.recover(t, 8)
        with self.assertRaises(ValueError):
            rim.recover(self.r, 5)
        with self.assertRaises(ValueError):
            rim.recover([(0, 0, 0, 2)]*3, 1)

    def test_integer_interval(self):
        for g in (1, 3, 10):
            for v in range(-17, 18):
                for k in range(-5, 10):
                    ok = [b for b in range(5, 50)
                          if abs((b-1)*(2*k-g)-6*v) <= g*(b+3)]
                    try:
                        lo, hi = rim.candidates(g, v, k)
                    except ValueError:
                        self.assertFalse(ok)
                    else:
                        self.assertEqual(ok, [b for b in range(5, 50)
                                              if lo <= b and (hi is None or b <= hi)])

    def test_polarity(self):
        digits = [i%13-6 for i in range(521)]
        a = 0
        for i, d in enumerate(digits):
            self.assertEqual(rim.evaluate(digits, i), a)
            a = -2*a+d
        self.assertEqual(rim.evaluate(digits, len(digits)), a)

    def test_neighbors(self):
        for k in (6, 7, 8, 13, 32, 79, 131):
            pair = rim.neighbors(k)
            self.assertEqual([b for b, _, _ in pair], [2**k-2, 2**k-1])
            self.assertEqual(*(list(rim.symbols(r)) for _, _, r in pair))
            for b, x, rows in pair:
                y = step(b, step(b, x))
                d = 2*k-1
                self.assertEqual((len(x), len(y)), (4*k, 4*k+1))
                self.assertEqual((x[:d], x[-d:]), (y[:d], y[-d:]))
                self.assertEqual(len(rows), d+1)
                with self.assertRaises(ValueError):
                    rim.record(b, (0,)+x, 1, None, d)
        with self.assertRaises(ValueError):
            rim.neighbors(5)

    def test_three_digit_loop(self):
        x, u, y = rim.triple197.certify(rim.triple197.read()[0])[3]
        w = len(x)
        r = rim.record(197, x+u*8+y, 3, w, w+3)
        self.assertEqual(rim.recover(r, w), 197)
        self.assertEqual(rim.identify(3, rim.symbols(r)), (197, 14))
        with self.assertRaises(ValueError):
            rim.record(197, x+u*8+y, 3, w, w+1)

    def test_coverage(self):
        d = self.data
        rows = d["examples"]
        self.assertEqual((d["records"], d["bases"], d["pairs"]), (177, 175, 8715696))
        self.assertEqual({r["growth"] for r in rows}, {2, 3, 4})
        self.assertEqual(max(r["prefix"] for r in rows), 33)
        for r in rows:
            self.assertLessEqual(r["prefix"], r["bound"])
            self.assertLessEqual(r["base"]**2, 2**(r["bound"]-2))
        self.assertEqual(len(d["adjacent_bases"]), 127)


if __name__ == "__main__":
    unittest.main()
