from itertools import product
import json
import unittest

from scripts import binary_finite as finite, binary_loops as loops, strip_periods as strips


class FiniteLimit(unittest.TestCase):
    def test_report(self):
        result = finite.report()
        self.assertEqual(result, json.loads(finite.REPORT.read_text()))
        self.assertEqual(result["integers"], 124)

    def test_every_alignment(self):
        for v in range(1, 11):
            m, h = finite.peak(v), finite.ties(v)
            finite_set, infinite_set = set(), set()
            for x in ((0, 1), (1, 0)):
                for y in product(range(2), repeat=v):
                    # More than four joint periods force a repeated state.
                    def seen(n):
                        return any(strips.trace(2, x, y, divmod(p, 2), n) for p in range(4))
                    if seen(8*v):
                        infinite_set.add((x, y))
                    else:
                        self.assertFalse(seen(m+1))
                        if seen(m):
                            finite_set.add((x, y))
            self.assertEqual(len(infinite_set), 2*loops.counts(v)[0][v])
            self.assertEqual(finite_set, {finite.select(v, i)[:2] for i in range(2*h)})

    def test_words(self):
        for v, expected in (
                (2, ["11"]), (3, ["111"]), (4, ["1001"]), (6, ["101001"]),
                (8, ["10100101"]), (9, ["010010100", "010011010"]),
                (10, ["1010101001"]), (14, ["10101010100101"])):
            got = ["".join(map(str, finite.select(v, i)[1])) for i in range(finite.ties(v))]
            self.assertEqual(got, expected)
        self.assertEqual(finite.peak(603), 1803)
        self.assertEqual(finite.ties(603), 2)
        self.assertEqual(finite.peak(602), 1802)
        self.assertEqual(finite.ties(601), 2**99)

    def test_errors(self):
        for func in (finite.peak, finite.ties):
            for n in (-1, 0):
                with self.assertRaises(ValueError):
                    func(n)
        for v in (1, 2, 3, 4, 5, 8, 9, 21):
            for i in (-1, 2*finite.ties(v)):
                with self.assertRaises(ValueError):
                    finite.integer(v, i)


if __name__ == "__main__":
    unittest.main()
