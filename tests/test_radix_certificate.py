"""Tests of one-shift certification, exact duration and uneven delays."""

import json
import unittest

from scripts import radix_certificate as rc


def shift(b, x):
    """Number of additions to reach b*x, stopping at the first overshoot."""
    n = x
    i = 0
    while n < b*x:
        z, y = n, 0
        while z:
            z, d = divmod(z, b)
            y = b*y+d
        n += y
        i += 1
    return i if n == b*x else None


class ShiftTests(unittest.TestCase):
    def test_reports(self):
        report = rc.verify()
        self.assertEqual(report, json.loads(rc.REPORT.read_text()))
        self.assertEqual(sum(x["inputs"] for x in report["native"]), 13958643708)
        self.assertEqual([x["matches"] for x in report["native"]], [1289, 26, 4, 1])
        proof = json.loads(rc.LEAN.read_text())
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(proof["wrong_proof_rejected_by_both"], "Shift.characterization")
        for name in rc.KEYS:
            self.assertIn("theorem "+name, "\n".join(proof["statements"]))

    def test_durations(self):
        for d in range(8, 39):
            shapes = {a: min(rc.power_cuts.heights(a)) for a in rc.shapes(d)}
            for k in range(1, d-5):
                at_least = {a for a, count in shapes.items() if count >= k}
                self.assertEqual(len(at_least), rc.amount(d, k))
                self.assertEqual(at_least, set(rc.shapes(d, k)))
            self.assertEqual(list(rc.shapes(d, d-7)), [(d-4, 4)])
        self.assertEqual(rc.amount(7), 0)
        self.assertEqual(rc.amount(200), 109461497917277584513)
        self.assertEqual(rc.amount(200, 2), 313094736680283703)
        with self.assertRaises(ValueError):
            rc.amount(6, 0)

    def test_two_delays(self):
        self.assertEqual([shift(3, 104*3**i) for i in range(3)], [1, 2, None])
        self.assertEqual(rc.revisit(3, rc.mersenne(2)), 16)
        self.assertEqual([shift(2, 756*2**i) for i in range(4)], [2, 2, 2, None])
        for b in range(2, 17):
            p = b.bit_length()
            for x in range(1, 1800):
                h = shift(b, x)
                if h is None:
                    continue
                if x % b**2 == 0:
                    self.assertEqual(1 << (h-1), b)
                k = shift(b, b*x)
                if k is None:
                    continue
                if b == 1 << (p-1):
                    self.assertEqual((h, k), (p, p))
                else:
                    self.assertEqual((b, h, k), ((1 << p)-1, 1, p))
                    self.assertIsNone(shift(b, b*b*x))

    def test_domains(self):
        r = 4
        lines = ["D 4 %s %s" % (d, 15*16**(d-1)) for d in range(1, 9)]
        expected = rc.predicted(r)
        witness = "X 4 8 285208320 1"
        raw = "\n".join([*lines, witness])
        rc.compare(r, expected, raw)
        for wrong in (lines, lines+[witness, witness], lines[1:]+[witness],
                      lines+[witness[:-1]+"2"]):
            with self.assertRaises(ValueError):
                rc.compare(r, expected, "\n".join(wrong))
