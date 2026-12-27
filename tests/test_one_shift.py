"""One-step shift dynamics and complete delay tests in Mersenne bases."""
from collections import Counter
import json
import unittest

from scripts import one_shift as one


class OneShiftTests(unittest.TestCase):
    def test_direct(self):
        # Independent of the fixed-width reversal used by the native search.
        for b in (3, 4, 5, 7, 8, 10, 15):
            first = set()
            pal = set()
            second = set()
            for x in range(1, 20001):
                y = x+one.reverse(b, x)
                if y == b*x:
                    first.add(x)
                elif y == 2*x and b & (b-1) == 0:
                    for _ in range(b.bit_length()-2):
                        y += one.reverse(b, y)
                    if y == b*x:
                        pal.add(x)
                elif b & (b+1) == 0:
                    for _ in range(b.bit_length()-1):
                        y += one.reverse(b, y)
                    if y == b*x:
                        second.add(x)
            table = [(one.mask_value(b, m), gaps) for d in range(4, 12)
                     for m, gaps in one.masks(d)]
            self.assertEqual(first, {x for x, _ in table if x <= 20000})
            if b & (b+1) == 0:
                self.assertEqual(second, {x*b for x, gaps in table
                                          if min(gaps) >= 3 and x*b <= 20000})
            elif b & (b-1) == 0:
                binary = {x for d in range(1, 11) for x in one.binary_palindromes(b, d)}
                self.assertEqual(pal, {x for x in binary if x <= 20000})

    def test_reports(self):
        report = json.loads(one.REPORT.read_text())
        self.assertEqual(report, one.verify(report["scans"]))
        totals = Counter()
        for row in report["scans"]:
            for k, hits in row["hits"]:
                totals[k] += len(hits)
        self.assertEqual(totals, {1: 225, 2: 280, 3: 71, 4: 26, 5: 10})
        self.assertEqual(sum(r["inputs"] for r in report["scans"]), 3255402159)
        self.assertEqual(report["intermediate"], [[17, 84544, 3, [1]],
                         [17, 1521792, 3, [1]], [29, 737360, 3, [1]]])
        proof = json.loads(one.LEAN.read_text())
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(proof["wrong_proof_rejected_by_both"], one.KEYS[0])
        for name in one.KEYS:
            self.assertIn("theorem "+name, "\n".join(proof["statements"]))

    def test_earliest(self):
        for b in range(3, 1001):
            x = one.mask_value(b, "11")
            self.assertEqual(x, (b+1)*(b*b-1))
            for _ in range(b.bit_length()):
                r = one.reverse(b, x)
                self.assertNotEqual(r, x)
                x += r
            self.assertEqual(x, one.reverse(b, x))
        for kind, first in [("other", [4, 9, 10]), ("power", [4, 5, 9, 10]),
                            ("mersenne", [4, 8, 9, 10])]:
            self.assertEqual([i for i, n in enumerate(one.extremal_counts(kind, 10)) if n], first)
        self.assertEqual(one.extremal_counts("other", 200)[200], 316816790665)
        self.assertEqual(one.wide_count(200), 7745743850155768)

    def test_boundary(self):
        self.assertTrue(one.quick("power", (3,)))
        self.assertFalse(one.quick("other", (3,)))
        self.assertTrue(one.quick("mersenne", (2, 2, 2)))
        self.assertFalse(one.quick("power", (2, 2, 2)))
        self.assertEqual(one.verify_word(10, "11", (2,)), 1089)
        self.assertEqual(one.verify_word(10, "111", (3,)), 10989)
        self.assertEqual(one.verify_word(3, "111", (3,)), 104)
        self.assertEqual(one.verify_word(7, "111", (3,)), 2736)

    def test_bad_scan(self):
        with self.assertRaises(ValueError):
            one.parse(3, "D 3 1 2 0 2\n")
        with self.assertRaises(ValueError):
            one.parse(4, "X 4 1 1 1\nX 4 1 1 2\n")
        with self.assertRaises(ValueError):
            one.kind(2)
