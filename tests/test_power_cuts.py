"""Moving-cut counts, paths, signatures and proof statements."""
import json
from math import comb
import unittest

from scripts import power_cuts as pc


class PowerCutsTests(unittest.TestCase):
    def test_reports(self):
        report = pc.verify()
        self.assertEqual(json.loads(pc.REPORT.read_text()), report)
        self.assertEqual(report["samples"][3]["classes"], 5247838801737110643)
        rows = report["census"]["per_base"]
        self.assertEqual([sum(r[i] for r in rows) for i in range(1, 4)],
                         [9029948, 152632, 121960])
        proof = json.loads(pc.LEAN.read_text())
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertTrue(proof["wrong_proof_rejected_by_both"])
        for name in pc.KEYS:
            self.assertIn("theorem "+name, "\n".join(proof["statements"]))

    def test_from_labels(self):
        for d in range(7, 30):
            labels = list(pc.labels(d-7))
            self.assertEqual(len(labels), pc.classes(d)[d])
            seeds = [a for lab in labels for a in pc.generate((d-sum(lab), *lab))]
            self.assertEqual(len(seeds), pc.images(d, 0)[d])
            for n in range(d-7):
                restricted = sum(all(h <= 1 or h > n+1 for h in pc.heights(a)) for a in seeds)
                self.assertEqual(restricted, pc.images(d, n)[d])

    def test_moving_cuts(self):
        a = (3, 4, 3, 4)
        x = pc.encode(4, a)
        for stage in ("10323001032300", "11312011131201", "22131122213112",
                      "103323010332300"):
            self.assertEqual(x, tuple(map(int, stage)))
            x = pc.step(4, x)
        self.assertEqual(pc.advance(a), (4, 3, 4, 4))
        self.assertEqual(pc.meeting(a, pc.advance(a)), 15)
        self.assertIsNone(pc.meeting(a, (7, 7)))
        with self.assertRaises(ValueError):
            pc.heights((3, 3))
        with self.assertRaises(ValueError):
            pc.images(7, -1)

    def test_sharp(self):
        for d in range(9, 101):
            x, y = (d-4, 4), (d-5, 5)
            self.assertEqual(pc.meeting(x, y), 2*d-8)
            self.assertEqual(pc.images(d, d-9)[d]-pc.classes(d)[d], 1)
            self.assertEqual(pc.images(d, d-8)[d], pc.classes(d)[d])
        self.assertEqual(pc.classes(14)[14], 2)
        self.assertEqual(pc.classes(21)[21], sum(comb(14-6*i, i) for i in range(3)))
