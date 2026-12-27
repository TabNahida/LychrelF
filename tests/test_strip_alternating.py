from itertools import product
import json
import unittest

from scripts import strip_alternating as alt, strip_limits as limits, strip_periods as strips


class StripAlternating(unittest.TestCase):
    def test_census(self):
        report = alt.report(json.loads(limits.REPORT.read_text()))
        self.assertEqual(report, json.loads(alt.REPORT.read_text()))
        self.assertEqual((report["jobs"], report["native_maximizers"]-report["pairs"]), (34, 24))

    def test_sizes(self):
        for b, v, n in ((4, 3, 2), (5, 3, 38), (10, 3, 88), (4, 5, 2),
                        (4, 7, 24), (4, 11, 340), (10, 7, 116), (10, 9, 462)):
            self.assertEqual(alt.number(b, v), n)
        for b, v in ((3, 3), (4, 2), (7, 1), (8, 6)):
            with self.assertRaises(ValueError):
                alt.number(b, v)
        for k in (-1, 88):
            with self.assertRaises(ValueError):
                alt.select(10, 3, k)

    def test_whole_set(self):
        for b, v in ((4, 3), (5, 3), (6, 3), (4, 5)):
            m = limits.limit(b, 2, v)
            expected = {}
            for x in product(range(b), repeat=2):
                if not strips.primitive(x):
                    continue
                for y in product(range(b), repeat=v):
                    if not strips.primitive(y):
                        continue
                    starts = {h for h in product(range(2), repeat=2)
                              if strips.trace(b, x, y, h, m)}
                    if starts:
                        expected[x, y] = starts
            n = alt.number(b, v)
            got = [alt.select(b, v, i) for i in range(n)]
            self.assertEqual(len(expected), n)
            self.assertEqual(set(expected), {(x, y) for x, y, _ in got})
            self.assertTrue(all(h in expected[x, y] for x, y, h in got))
            self.assertEqual(sum(map(len, expected.values())), alt.verify(b, v)[1])

    def test_collision(self):
        for b in range(5, 16):
            for x in range(b-1):
                pairs = alt.triples(b, x, x+1)
                self.assertEqual({w: sorted(starts) for w, starts in pairs.items() if len(starts) > 1},
                                 {(x+1, x+1, x-1): [0, 1]} if 1 <= x <= b-3 else {})

    def test_index(self):
        for b, v in ((4, 11), (10, 9), (12, 7), (19, 3)):
            n = alt.number(b, v)
            got = [alt.select(b, v, i) for i in range(n)]
            self.assertEqual(len({(x, y) for x, y, _ in got}), n)
            for x, y, h in got:
                strips.integer(b, x, y, h, limits.limit(b, 2, v), cycle=False)
        for b, v in ((10**15+1, 3), (100003, 101), (4, 501)):
            n = alt.number(b, v)
            for i in (0, 2, n//3, n//2, n-1):
                x, y, h = alt.select(b, v, i)
                strips.integer(b, x, y, h, limits.limit(b, 2, v), cycle=False)


if __name__ == "__main__":
    unittest.main()
