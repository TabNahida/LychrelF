"""Arithmetic checks for the binary three-step characterization."""

from collections import Counter
import json
import unittest

from scripts import triple_pal as tp


class TriplePalTests(unittest.TestCase):
    def test_replay(self):
        report = tp.verify()
        self.assertEqual(report, json.loads(tp.REPORT.read_text()))
        self.assertEqual((report["palindromes"], report["matches"]), (536870910, 10814))
        self.assertEqual(report["counts"]["200"], 20659429692245)
        proof = json.loads(tp.LEAN.read_text())
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertTrue(proof["wrong_proof_rejected_by_both"])
        for name in tp.KEYS:
            self.assertIn("theorem "+name, "\n".join(proof["statements"]))

    def test_both_widths(self):
        prev = Counter()
        for d in range(1, 18):
            now = Counter(x + int(format(x, "b")[::-1], 2)
                          for x in range(1 << (d-1), 1 << d))
            result = Counter()
            for word in tp.words(d):
                y = int(word, 2)
                exps = tuple(n.bit_length()-1 for n in (now[y], prev[y]))
                self.assertEqual((now[y], prev[y]), tuple((1 << k) if k >= 0 else 0
                                                        for k in exps))
                result[exps] += 1
            self.assertEqual(result, tp.parents(d))
            prev = now
        self.assertEqual(tp.small()[-3:], [[13, 4617, 2], [13, 5397, 2], [13, 5805, 12]])

    def test_odd_center_and_packet_order(self):
        self.assertEqual(list(tp.words(7)), ["1011101"])
        self.assertEqual(list(tp.words(15)), ["101111111111101", "101101000101101"])
        self.assertEqual(tp.parents(15), {(-1, 0): 1, (3, 1): 1})
        for d in range(6, 43):
            seen = set()
            for word in tp.words(d):
                y = int(word, 2)
                self.assertEqual(word, word[::-1])
                self.assertEqual(tp.rev(3*y), 5*y)
                for v in (2*y, 3*y, 8*y):
                    self.assertNotEqual(tp.rev(v), v)
                    self.assertNotIn(v, seen)
                    seen.add(v)
            self.assertEqual(len(seen), 3*tp.number(d))
        self.assertEqual(tp.number(5), 0)
        self.assertEqual(tp.number(6), 1)
