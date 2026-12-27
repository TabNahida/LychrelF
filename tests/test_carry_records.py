"""Bases and digits recovered from column carry codes."""
from itertools import product
import json
import unittest

from scripts import carry_records as cr


class CarryRecordTests(unittest.TestCase):
    def test_known_shifts(self):
        for p, b, word, code in [
            (2, 3, [1, 0, 2, 1, 2, 0], [1, 2, 2, 2, 1, 1]),
            (3, 17, [1, 0, 3, 9, 3], [1, 2, 1, 2, 1]),
            (3, 29, [1, 1, 6, 22, 6], [1, 3, 1, 3, 1]),
            (3, 53, [1, 0, 11, 29, 22, 29, 12], [1, 2, 2, 4, 2, 2, 1]),
        ]:
            self.assertEqual(cr.replay(p, b, word)[0], code)
            n, t = cr.fraction(p, tuple(code))
            self.assertEqual(n, b*t)
        self.assertEqual(cr.fraction(2, [1, 2, 2, 2, 1, 1]), (-27, -9))

    def test_two_formulas_even_for_impossible_codes(self):
        for p in (2, 3):
            m = 1 << (p-1)
            self.assertEqual(cr.replay(p, 2*m, [1]), ([1], list(range(p))))
            for d in range(2, 7):
                for inner in product(range(2*m), repeat=d-2):
                    n, t = cr.fraction(p, (1, *inner, 1))
                    self.assertEqual(t % m, 1)
                    self.assertLessEqual(abs(n), 4*d*m**((d+1)//2))

    def test_large_bases(self):
        for p in (2, 3, 8, 28, 500):
            m = 1 << (p-1)
            for d in (7, 8, 9, 10, 30):
                b, a = cr.avoiding(p, d)
                self.assertEqual((len(a), a[-1]), (d, 3*m))
                self.assertFalse(cr.replay(p, b, a)[1])
            b = 2*m-1
            self.assertFalse(cr.replay(p, b, [1, 0, b-1, b-2, b-1, 0])[1])
            if p >= 3:
                b = m*m+m//2-1
                self.assertEqual(cr.replay(p, b, [1, 0, m-1, b-2*m, m-1])[1], [1])

    def test_saved_solutions(self):
        listing = cr.LIST.read_text()
        data = json.loads(cr.REPORT.read_text())
        self.assertEqual(len(cr.JOBS), 136)
        self.assertEqual(cr.verify(cr.restore(listing), data["work"]), (data, listing))
        self.assertEqual([data[k] for k in ("shifts", "nonpalindromes", "nonpal_bases",
                                           "with_visits")], [72108, 3523, 296, 225])

    def test_invalid(self):
        one = "W 2 2 4 1 1\nZ 2 2 1 1 1\n"
        two = "W 2 2 4 1 1\nZ 2 2 1 1\n"
        w = cr.compare(one, two, [(2, 2)])
        self.assertEqual(cr.verify(*w, jobs=[(2, 2)])[1], "")
        for op, args in [
            (cr.compare, (one, two.replace("4", "5"), [(2, 2)])),
            (cr.read, (one,)),
            (cr.fraction, (2, [1, 4, 1])),
            (cr.fraction, (3, [0, 1])),
            (cr.replay, (2, 3, [1, 0, 2, 1, 2, 1])),
        ]:
            with self.assertRaises(ValueError):
                op(*args)


if __name__ == "__main__":
    unittest.main()
