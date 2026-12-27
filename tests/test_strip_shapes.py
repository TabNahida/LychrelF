from itertools import product
import json
import unittest

from scripts import strip_shapes as shape, strip_periods as strips, strip_limits as limits


class StripShapes(unittest.TestCase):
    def test_census(self):
        result = shape.report(json.loads(limits.REPORT.read_text()))
        self.assertEqual(result, json.loads(shape.REPORT.read_text()))
        self.assertEqual((result["jobs"], result["native_maximizers"]), (121, 630))

    def test_labels(self):
        for b, u, v, count in ((3, 3, 5, 2), (10, 3, 5, 14), (10, 3, 4, 16), (4, 7, 5, 2)):
            words = list(shape.patterns(b, u, v))
            self.assertEqual(len(words), count)
            self.assertEqual(len(set((a, z) for a, z, _ in words)), count)
            self.assertEqual([shape.flip(b, *item) for item in words[::2]], words[1::2])
        for args in ((2, 3, 4), (3, 2, 5), (4, 6, 9)):
            with self.assertRaises(ValueError):
                shape.slots(*args)

    def test_reversing_the_match(self):
        for b, u, v in ((3, 4, 7), (3, 5, 9), (4, 5, 7), (10, 5, 8), (19, 11, 17)):
            m = limits.limit(b, u, v)

            def back(w):
                return tuple(w[(m-1-i) % len(w)] for i in range(len(w)))

            out = set()
            for x, y, state in shape.patterns(b, u, v):
                _, (c, d) = strips.trace(b, x, y, state, m)
                out.add((back(y), back(x), (d, c)))
            self.assertEqual(out, set(shape.patterns(b, v, u)))

    def test_compare_whole_set(self):
        for b, u, v in ((3, 3, 4), (3, 3, 5), (4, 3, 4)):
            m = limits.limit(b, u, v)
            actual = set()
            for x in product(range(b), repeat=u):
                if not strips.primitive(x):
                    continue
                for y in product(range(b), repeat=v):
                    if not strips.primitive(y):
                        continue
                    for state in product(range(2), repeat=2):
                        if strips.trace(b, x, y, state, m):
                            actual.add((x, y, state))
            self.assertEqual(actual, set(shape.patterns(b, u, v)))


if __name__ == "__main__":
    unittest.main()
