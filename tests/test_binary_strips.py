from itertools import product
import json
import unittest

from scripts import binary_strips as bits, strip_periods as strips


class BinaryStrips(unittest.TestCase):
    def test_census(self):
        data = json.loads(bits.REPORT.read_text())
        self.assertEqual(bits.report(data["rows"]), data)
        self.assertEqual((data["jobs"], data["native_unbounded"]), (96, 7))

    def test_modular_edges(self):
        t = bits.table()
        self.assertEqual(len(t), 12)
        for x, y, p in product(range(2), range(2), range(4)):
            step = strips.trace(2, (x,), (y,), divmod(p, 2), 1)
            if step is None:
                self.assertNotIn((x, y, p), t)
            else:
                self.assertEqual(divmod(t[x, y, p], 2), step[1])

    def test_coprime(self):
        for u, v in ((2, 9), (21, 2), (3, 2), (2, 33)):
            self.assertTrue(bits.unbounded(u, v))
            x, y, h = bits.witness(u, v)
            for m in (1, 3, u*v-1, u*v, u*v+1, 4*u*v):
                inp, out = strips.integer(2, x, y, h, m)
                self.assertEqual(len(inp), 2*m+6)
                self.assertEqual(len(inp), len(out))
        for u, v in ((2, 7), (3, 5), (9, 4), (8, 3), (10, 11)):
            self.assertFalse(bits.unbounded(u, v))
            with self.assertRaises(ValueError):
                bits.witness(u, v)
        for u, v in ((6, 9), (1, 2), (2, 4)):
            with self.assertRaises(ValueError):
                bits.unbounded(u, v)

    def test_every_short_pair(self):
        for u, v in ((2, 3), (2, 5), (2, 7), (2, 9), (3, 4), (3, 5), (4, 5)):
            best = count = visits = 0
            for x in product(range(2), repeat=u):
                if not strips.primitive(x):
                    continue
                for y in product(range(2), repeat=v):
                    if not strips.primitive(y):
                        continue
                    for h in product(range(2), repeat=2):
                        if strips.trace(2, x, y, h, v) is None:
                            continue
                        visits += 1
                        stop = next((m-1 for m in range(v+1, 4*u*v+1)
                                     if strips.trace(2, x, y, h, m) is None), 4*u*v)
                        if stop > best:
                            best, count = stop, 0
                        count += stop == best
            data = json.loads(bits.REPORT.read_text())
            r = next(r for r in data["rows"] if r[1:3] == [u, v])
            self.assertEqual(r[3:6], [-1 if best == 4*u*v else best, count, visits])


if __name__ == "__main__":
    unittest.main()
