import unittest

from scripts import shift_languages as sl
from scripts.shift_visits import check_word


def small_words(edges, ends, depth):
    layer = [(0, (), ())]
    for _ in range(depth+1):
        new = []
        for i, left, right in layer:
            e, d = ends[i]
            if e:
                yield left+right
            if d is not None:
                yield left+(d,)+right
            new += [(j, left+(h,), (l,)+right) for (h, l), j in edges[i].items()]
        layer = new


class ShiftLanguages(unittest.TestCase):
    def test_report(self):
        result = sl.verify()
        sl.store(sl.REPORT, result, False)
        self.assertEqual([x["paired_rank"] for x in result["cases"]],
                         [9, 16, 42, 16, 16, 12, 12])

    def test_words(self):
        for c, p in ((1, 3), (1, 8), (3, 2), (3, 3), (3, 4), (3, 7),
                     (sl.CUBIC, 3), (sl.CUBIC, 6)):
            b, adj, ends = sl.table(c, p)
            words = list(small_words(adj, ends, 11))
            self.assertEqual(len(words), sum(sl.counts(adj, ends, 23)))
            for word in words:
                self.assertEqual(check_word(b, p, word), (1,) if c == 1 else ())
            for read_low in (False, True):
                halves = {(len(w), (w[::-1] if read_low else w)[:len(w)//2]) for w in words}
                self.assertEqual(len(halves), len(words))

    def test_recover(self):
        for c, p, k in [(1, 5, 5), (3, 2, 7), (3, 3, 17), (sl.CUBIC, 4, 24)]:
            b, adj, ends = sl.table(c, p)
            w = next(w for w in small_words(adj, ends, k//2) if len(w) == k)
            for low in (True, False):
                half = (w[::-1] if low else w)[:k//2]
                self.assertEqual(sl.complete(c, p, half, low, bool(k % 2)), (b, list(w)))
        self.assertIsNone(sl.complete(1, 3, [0, 1, 1]))

    def test_symbolic_large(self):
        for c in (1, 3, sl.CUBIC):
            b, adj, ends = sl.table(c, 107)
            w = next(small_words(adj, ends, 7))
            self.assertEqual(check_word(b, 107, w), (1,) if c == 1 else ())
        with self.assertRaises(ValueError):
            sl.Poly(1, -1).sign()
        with self.assertRaises(ValueError):
            sl.divide(sl.Poly(2, 5), sl.Poly(4, 2))
        with self.assertRaises(ValueError):
            sl.table(sl.CUBIC, 2)

    def test_symmetric_packets(self):
        for p in (3, 4, 12):
            b, _, _ = sl.table(sl.CUBIC, p)
            h, _ = sl.blocks(b, 1 << (p-1))
            for runs in ([0], [5], [1, 0, 1], [1, 2, 3, 2, 1], [0]*13):
                w = sl.concatenate(b, h, runs)
                self.assertEqual(check_word(b, p, w), ())
        for b, p, h in ((10, 2, [1, 1, 3, 5, 0, 4, 5]), (7, 3, [1, 0, 6])):
            times = check_word(b, p, sl.concatenate(b, h, [0]))
            self.assertEqual(check_word(b, p, sl.concatenate(b, h, [2, 1, 0, 1, 2])), times)
        with self.assertRaises(ValueError):
            sl.concatenate(7, [1], [0, 1, 2])

    def test_base_53(self):
        _, adj, ends = sl.table(3, 3)
        a = sl.counts(adj, ends, 17)
        self.assertEqual(a[:-1], [sl.fibonacci(i) for i in range(17)])
        self.assertEqual((a[-1], sl.fibonacci(17)), (11, 10))


if __name__ == "__main__":
    unittest.main()
