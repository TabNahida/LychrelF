"""Cross-check the layer bounds, inverse signatures and sharp witnesses."""
from collections import defaultdict
import json
import unittest

from scripts import quad_delay as q
from scripts import quad_layers as p


class TestLayers(unittest.TestCase):
    def test_interpolants(self):
        for k, name in p.MODULE.items():
            path = p.ROOT/"formal"/(name+".lean")
            self.assertEqual(p.Interpolants().lean_bound(k), path.read_text())

    def test_short_middle_inverse(self):
        # Compare every inverse with ordinary addition for both center parities.
        h = p.Reference()
        for m in range(8):
            groups = defaultdict(set)
            for n in q.continuations(h.tree, 1, m):
                y = n
                for _ in range(3):
                    y = q.add(y)
                w = q.digits(y)
                if len(w) == m+5 and w.startswith("103") and w.endswith("00"):
                    groups[q.members(y)[0], w[2+(m+1)//2] if m % 2 == 0 else ""].add(q.digits(n))
            for y in q.continuations(h.tree, h.bounded(m+1), m+1):
                digit = q.digits(y)[2+(m+1)//2] if m % 2 == 0 else ""
                expected = groups[q.members(y)[0], digit]
                self.assertEqual(sorted(expected), sorted(p.incoming(y)))

    def test_exact_counts(self):
        summary = p.report(p.TRACES.read_text())
        self.assertEqual(summary, json.loads(p.REPORT.read_text()))
        a, b = summary["shortest"]
        self.assertEqual((a["width"], a["inputs"], a["classes"]), (38, 41713056, 38))
        self.assertEqual((b["width"], b["inputs"], b["classes"]), (48, 405876096, 10))
        self.assertEqual((a["merge_step"], b["merge_step"]), (7, 4))
        self.assertEqual((a["affine_round"], b["affine_round"]), (11, 13))
        self.assertEqual((a["first_three"], b["first_three"]), ([8, 11, 11], [8, 10, 14]))

    def test_all_depths_example(self):
        n = 23605523388080941025623210992
        previous = []
        for j in range(111):
            w = q.digits(n)
            depth = p.layer_count(w)
            self.assertEqual(depth, 0 if j < 8 else 1 if j < 10 else 2 if j < 14 else (j-8)//2)
            if j >= 15:
                self.assertEqual(w, "103"+previous[-2][2:-2]+"000")
            previous.append(w)
            n = q.add(q.add(q.add(n)))

    def test_second_sharp(self):
        n = 22511981363720587770864
        rows, waits, affine = p.orbit(q.digits(n))
        self.assertEqual((waits, affine), ([8, 11, 11], 11))
        self.assertEqual(rows[7], 435367894083273261157665)

    def test_wrong_counts_rejected(self):
        text = p.TRACES.read_text()
        for wrong in (text.replace("2985984", "2985985", 1),
                      text.replace("D 2 4 0 0 0", "D 2 4 0 0 1"),
                      text[:text.rindex("H ")]):
            with self.assertRaises(ValueError):
                p.report(wrong)

    def test_do_not_confuse_rounds_and_steps(self):
        data = json.loads(p.REPORT.read_text())
        for k, row in enumerate(data["shortest"], 2):
            branches, _, _ = p.orbit(row["quaternary"])
            self.assertFalse(p.candidate(branches[6], row["width"]+2, k))
            self.assertTrue(p.candidate(branches[3], row["width"]+1, k))
            self.assertIn(row["quaternary"], p.incoming(branches[3]))


if __name__ == "__main__":
    unittest.main()
