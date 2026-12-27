import json
from itertools import product
import unittest

from scripts import strip_limits as limits, strip_periods as strips


def reference(b, u, v):
    """Independent, tiny exhaustive check using only ordinary addition with carries."""
    best = count = complete = 0

    def words(k):
        return (w for w in product(range(b), repeat=k) if strips.primitive(w))

    states = list(product((0, 1), repeat=2))
    # For each incoming low and outgoing high carry, look up the unique
    # inner state by independently trying both unknown bits.
    lookup = {}
    for a, d in states:
        for c, e in states:
            for s in range(2*b-1):
                if (s+a)//b == c and (s+e)//b == d:
                    key = a, d, (s+a) % b, (s+e) % b
                    if key in lookup:
                        raise AssertionError("nondeterministic column")
                    lookup[key] = c, e
    for x, y, start in product(words(u), words(v), states):
        a, d = start
        j = 0
        while (t := lookup.get((a, d, x[j % u], y[j % v]))) is not None:
            a, d = t
            j += 1
            if j >= 4*u*v:
                raise AssertionError("infinite coprime pair")
        complete += j >= v
        if j > best:
            best, count = j, 0
        count += j == best
    return [b, u, v, best, count, complete]


class StripLimits(unittest.TestCase):
    def test_native_table(self):
        data = json.loads(limits.REPORT.read_text())
        self.assertEqual(limits.report(data["rows"]), data)
        self.assertEqual(len(data["rows"]), 164)
        for b, u, v in ((3, 2, 3), (3, 3, 4), (3, 3, 5), (4, 2, 3), (5, 2, 3)):
            self.assertIn(reference(b, u, v), data["rows"])

    def test_finite(self):
        for u, v, lengths in [(3, 4, [16, 16, 16]), (3, 5, [20, 28, 28]),
                              (2, 3, [9, 7, 5]), (2, 9, [19, 13, 13]),
                              (2, 17, [35, 21, 21]), (5, 2, [13, 9, 9])]:
            self.assertEqual([limits.limit(b, u, v) for b in (3, 4, 10)], lengths)
        self.assertIsNone(limits.limit(10, 6, 10))
        self.assertIsNone(limits.limit(3, 2, 2))
        for args in ((2, 3, 5), (3, 1, 2)):
            with self.assertRaises(ValueError):
                limits.limit(*args)

    def test_alternating(self):
        for b in (3, 4, 5, 10):
            for v in range(3, 100, 2):
                m = limits.limit(b, 2, v)
                for a, z in ((2, v), (v, 2)):
                    x, y, start = limits.extremal(b, a, z)
                    self.assertEqual((len(x), len(y)), (a, z))
                    self.assertTrue(strips.primitive(x) and strips.primitive(y))
                    self.assertIsNotNone(strips.trace(b, x, y, start, m))
                    self.assertIsNone(strips.trace(b, x, y, start, m+1))

    def test_integer(self):
        x, y, start = limits.extremal(10, 3, 5)
        n = 19111219111909119909199909999900211220212020220020300020000010
        out = str(n+int(str(n)[::-1]))
        w, z = strips.integer(10, x, y, start, 28, cycle=False)
        self.assertEqual(strips.value(10, w), n)
        self.assertEqual(str(strips.value(10, z)), out)
        self.assertEqual(out[2:30], ("11122"*6)[:28])
        self.assertEqual(out[::-1][2:30], ("211"*10)[:28])


if __name__ == "__main__":
    unittest.main()
