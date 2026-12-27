from itertools import product
import json
import unittest

from scripts import ternary_strips as ternary, strip_limits as limits, strip_periods as strips


class TernaryStrips(unittest.TestCase):
    def test_census(self):
        data = ternary.report(json.loads(limits.REPORT.read_text()))
        self.assertEqual(data, json.loads(ternary.REPORT.read_text()))
        self.assertEqual((data["native_jobs"], data["native_maximizers"], data["integers"]),
                         (9, 26, 84))

    def test_words(self):
        for v in (3, 5, 7, 9, 11, 13, 15, 17, 19, 33, 65, 133):
            rows = list(ternary.patterns(v))
            self.assertIn(limits.alternating(3, v), rows)
            self.assertEqual(sorted(rows[::2]), sorted(ternary.all_paths(v)))
            self.assertEqual(len(rows), 6 if v % 8 == 1 else 2)
            self.assertEqual(len({(x, y[0]) for x, y, _ in rows}), len(rows))

    def test_full_product(self):
        for v in (3, 5, 7):
            m = limits.limit(3, 2, v)
            got = {(x, y, h) for x in product(range(3), repeat=2) if x[0] != x[1]
                   for y in product(range(3), repeat=v)
                   for h in product(range(2), repeat=2) if strips.trace(3, x, y, h, m)}
            self.assertEqual(set(ternary.patterns(v)), got)
        for v in (0, 1, 2, 6):
            with self.assertRaises(ValueError):
                list(ternary.patterns(v))


if __name__ == "__main__":
    unittest.main()
