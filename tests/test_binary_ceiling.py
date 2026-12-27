from itertools import product
import json
import unittest

from scripts import binary_ceiling as top, strip_periods as strips


class BinaryCeiling(unittest.TestCase):
    def test_ceiling(self):
        report = top.report()
        self.assertEqual(report, json.loads(top.REPORT.read_text()))
        self.assertEqual((report["finite_at_bound"], report["integers"]), (12, 206))

    def test_exact(self):
        for n in (5, 7, 11, 13, 25, 35, 121, 125):
            for u, v in ((2, n), (n, 2)):
                args = top.boundary(u, v)
                x, y, (a, _) = args
                self.assertEqual((len(x), len(y), a), (u, v, 0))
                self.assertIsNotNone(strips.trace(2, *args, 4*n))
                self.assertIsNone(strips.trace(2, *args, 4*n+1))
        for u, v in ((1, 3), (2, 4), (3, 4), (7, 3)):
            with self.assertRaises(ValueError):
                top.boundary(u, v)

    def test_boundaries(self):
        for u, v in ((2, 3), (2, 5), (2, 7), (3, 4), (3, 5), (4, 5)):
            lengths = [2*u*v, 2*u*v+1]
            any_path = [False, False]
            for row in product(range(2), repeat=u+v+2):
                x, y, h = row[:u], row[u:u+v], row[-2:]
                if strips.primitive(x) and strips.primitive(y):
                    for i, m in enumerate(lengths):
                        if strips.trace(2, x, y, h, m):
                            any_path[i] = True
            self.assertEqual(any_path, [u == 2, (u, v) == (2, 3)])
