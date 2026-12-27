"""Check the adaptive quaternary proof without invoking either compiler."""
import json
import unittest

from scripts import quad_delay as q, quad_sweeps as s


def source(n):
    return (s.ROOT/"formal"/(s.MODULE[n]+".lean")).read_text()


class TestSweeps(unittest.TestCase):
    def test_rules(self):
        texts = {n: source(n) for n in s.TARGETS}
        out = s.report(texts)
        self.assertEqual(out, json.loads(s.REPORT.read_text()))
        self.assertEqual(out["deadlines"], [9, 11, 14, 16, 18, 20, 22])
        self.assertEqual([c["max_depth"] for c in out["certificates"]], [10, 12, 15, 18])

    def test_guard_boundaries(self):
        for n in s.TARGETS:
            for i in range(s.DEADLINE[n]+1):
                j = s.guard_at(n, i)
                self.assertLessEqual(i+s.DEADLINE[n-j], s.DEADLINE[n])
                self.assertTrue(j == 1 or i+s.DEADLINE[n-j+1] > s.DEADLINE[n])
            self.assertEqual(s.guard_at(n, s.DEADLINE[n]+1), 0)

    def test_reject_bad_check(self):
        w = s.Sweep(4)
        rows = w.decode(source(4))
        i, k, j, b, a = rows[0]
        for bad in ((i, k-1, j, b, a), (i, k, 1, b, a), (i, k, j, 0, a)):
            with self.assertRaises(ValueError):
                w.verify([bad]+rows[1:])
        with self.assertRaises(ValueError):
            w.verify(rows[:-1])

    def test_reject_empty_conclusion(self):
        with self.assertRaises(ValueError):
            s.Sweep(4).depth(1, 1, 0)

    def test_reject_bad_cell(self):
        with self.assertRaises(ValueError):
            s.partitions("4 2 24\n0 0 0 0 0 0 1")
        with self.assertRaises(ValueError):
            s.partitions("4 2 24\n0 0 0 0 0 0 0")

    def test_witness(self):
        n = 23605523388080941025623210992
        first = {}
        for j in range(23):
            w = q.digits(n)
            self.assertEqual(len(w), 48+j)
            for k in range(3, 8):
                if w.startswith("10"+"3"*k) and w.endswith("0"*(k+2)):
                    first.setdefault(k, j)
            for i in range(3):
                n += int(q.digits(n)[::-1], 4)
                self.assertEqual(len(q.digits(n)), 48+j+(i == 2))
        self.assertEqual(first, {3: 14, 4: 16, 5: 18, 6: 20, 7: 22})


if __name__ == "__main__":
    unittest.main()
