"""Width classification and independent checks of the binary overlaps."""
import json
import unittest

from scripts import binary_overlap as bo


class BinaryOverlapTests(unittest.TestCase):
    def test_reports(self):
        obj = bo.verify()
        self.assertEqual(obj, json.loads(bo.REPORT.read_text()))
        self.assertEqual(len(obj["short_overlaps"]), 15)
        self.assertEqual([r["y"] for r in obj["short_overlaps"]
                          if r.get("positive_step_avoidance") and not r["palindrome"]],
                         ["1010010001"])
        log = json.loads(bo.LEAN.read_text())
        self.assertTrue(log["wrong_proof_rejected_by_both"])
        self.assertEqual(log["kernel_replay"], ["leanchecker", "nanoda_bin"])
        for name in bo.KEYS:
            self.assertIn("theorem "+name, "\n".join(log["statements"]))

    def test_integer_intersections(self):
        for d in (10,12,13,14,15):
            now, prev = bo.images(d), bo.images(d-1)
            direct = sorted(set(now).intersection(prev))
            formula = sorted(int("".join(map(str, x)), 2)
                             for x in bo.two_widths.words(2, d))
            self.assertEqual(direct, formula)
            for n in direct:
                # Parent pairs have odd outside sum, even for palindrome targets.
                for x in now[n]+prev[n]:
                    self.assertNotEqual(x, bo.rev(x))
                    self.assertEqual(x+bo.rev(x), n)

    def test_reject_wrong_entrances(self):
        with self.assertRaises(ValueError):
            bo.entrance("1010010001", 3, 4)
        with self.assertRaises(ValueError):
            bo.entrance("1010011011001", 2, None)
        with self.assertRaises(ValueError):
            bo.route("101101", 3)
        with self.assertRaises(ValueError):
            bo.sample("10100"+"1"*8+"01001000")

    def test_families(self):
        for k in range(40):
            bo.sample("10100"+"1"*(k+7)+"01001001")
        self.assertEqual(bo.route("1010011011001", 7), bo.route("101101000101101", 3, False))
