import json
import unittest
from itertools import product

from scripts import cadence as c
from scripts import verify_catalogue_export as replay


def feasible(a, rows, b):
    """Independent test with only integer operations on the forward turn."""
    z = [0]*len(a)
    d = c.denominator(a)
    for k, l in rows:
        shift = 0
        for i, mult in enumerate(a):
            shift = mult*(shift+z[i])+k[i]-b*l[i]
        start, rem = divmod(-shift, d)
        if rem:
            return False
        t, new = start, []
        for i, mult in enumerate(a):
            new.append(t)
            t = mult*(t+z[i])+k[i]-b*l[i]
        if t != start:
            return False
        z = new
    return True


class Cadence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(c.REPORT.read_text())
        cls.sample = next(r for r in cls.data["examples"] if r["base"] == 13)

    def test_turn(self):
        for a in [(4,), (8, 8), (16, 2, 4), (2, 2, 8, 2)]:
            d, order, part = c.parameters(a)
            self.assertGreaterEqual(order, 3)
            self.assertEqual(d % part, 0)
            for f in product(range(-2, 3), repeat=len(a)):
                u = c.lift(a, f)
                for i in range(len(a)):
                    self.assertEqual(a[i]*u[i]-u[(i+1) % len(a)], d*f[i])
        self.assertEqual(c.parameters((8, 8)), (63, 7, 7))
        self.assertEqual(c.parameters((16, 2, 4)), (127, 127, 127))

    def test_literal(self):
        family = c.catalogue()[13]
        a, rows = c.trace(13, family.word(12), family.schedule, 55, 56)
        self.assertEqual(a, (16, 2, 4))
        self.assertEqual(c.equation(a, rows, 55)[0], 13)
        self.assertEqual(json.loads(json.dumps(rows[:5])), self.sample["records"])
        self.assertEqual(list(c.prefixes(a, rows[:5])), [(13, 127**j) for j in range(1, 6)])
        self.assertEqual(c.identify(a, rows, 10**10), (13, 5, 127**5))
        self.assertIsNone(c.identify(a, rows[:4], 10**10))
        with self.assertRaises(ValueError):
            c.equation(a, rows, 0)
        with self.assertRaises(ValueError):
            c.trace(13, family.word(12), family.schedule, 0, 56)

    def test_progressions(self):
        for a in [(4,), (4, 4), (2, 8), (2, 2, 8), (8, 2, 2, 4)]:
            values = [0]*len(a)
            rows = []
            for j in range(6):
                inner = [((i+1)**2+3*j) % 11 for i in range(len(a))]
                l = [1 if not j else (j+2*i) % 3 for i in range(len(a))]
                k = [inner[(i+1) % len(a)] - a[i]*(inner[i]+values[i])+11*l[i]
                     for i in range(len(a))]
                rows.append((k, l))
                values = inner
            for t, (res, step) in enumerate(c.prefixes(a, rows), 1):
                for b in [*range(2, 90), 11+step, 11+2*step, 10+step]:
                    self.assertEqual(feasible(a, rows[:t], b), b % step == res)

    def test_inputs(self):
        for s in ("", "00", "01", "1010", "10001", "001x01", "000110"):
            with self.assertRaises(ValueError):
                c.groups(s)
        with self.assertRaises(ValueError):
            c.parameters((2, 2))
        with self.assertRaises(ValueError):
            c.equation((4,), [], 0)
        with self.assertRaises(ValueError):
            next(c.prefixes((4,), [([3], [0])]))
        with self.assertRaises(ValueError):
            c.identify((4,), [([1], [1])], 3)

    def test_coverage(self):
        data = self.data
        self.assertEqual((data["records"], data["bases"], data["schedules"], data["maximum"]),
                         (261, 248, 15, 21))
        for r in data["examples"]:
            a = c.groups(r["bits"])[2]
            n, m = r["depth"], r["modulus"]
            self.assertEqual((r["denominator"], r["order"], r["part"]), c.parameters(a))
            self.assertGreaterEqual(m**len(a), r["order"]**n)
            self.assertEqual(m % r["part"]**n, 0)
            self.assertGreater(r["base"]+m, c.CAP)
            self.assertLess(r["base"]-m, 2)
        proof = json.loads(c.LEAN.read_text())
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
        for name, h in proof["inputs"].items():
            self.assertEqual(replay.digest(c.ROOT/name), h)


if __name__ == "__main__":
    unittest.main()
