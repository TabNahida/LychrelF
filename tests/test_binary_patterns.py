from itertools import product
import json
import unittest

from scripts import binary_patterns as pats, strip_periods as strips


class BinaryPatterns(unittest.TestCase):
    def test_records(self):
        result = pats.report()
        self.assertEqual(result, json.loads(pats.REPORT.read_text()))
        self.assertEqual((result["vertices"], result["edges"]), (22, 24))
        self.assertEqual(pats.count(599), 2**100)

    def test_all_patterns(self):
        for v in (5, 7, 11, 13):
            paths = set()
            for y in product(range(2), repeat=v):
                if not strips.primitive(y):
                    continue
                for x in ((0, 1), (1, 0)):
                    for p in range(4):
                        if strips.trace(2, x, y, divmod(p, 2), 4*v):
                            paths.add((x, y, p))
            expected = [pats.select(v, i) for i in range(pats.count(v))]
            self.assertEqual(paths, set(expected))
            self.assertEqual(len(paths), len(expected))

    def test_indices(self):
        for v in (1, 2, 3, 4, 9, 15):
            with self.assertRaises(ValueError):
                pats.count(v)
        for i in (-1, 2):
            with self.assertRaises(ValueError):
                pats.select(7, i)
        for v in (5, 7, 35, 37):
            for i in range(pats.count(v)):
                x, y, p = pats.select(v, i)
                word, out = pats.integer(x, y, p, 4*v)
                self.assertEqual(len(word), 8*v+8)
                self.assertEqual(out[3:3+v], y)
                self.assertEqual(out[::-1][3:5], x)
