import json
import unittest

from scripts import decimal_parents as a


class DecimalParents(unittest.TestCase):
    def test_small(self):
        self.assertEqual(a.exhaustive(4), json.loads(a.REPORT.read_text())["least_targets"][:4])
        with self.assertRaises(ValueError):
            a.maximum(0)
        self.assertEqual([a.maximum(n) for n in (1, 2, 3, 4, 5, 6, 9, 15, 20, 21)],
                         [1, 1, 2, 2, 3, 3, 10, 74, 290, 556])

    def test_overlap(self):
        # The same parent 121 comes from both 110 and 92.
        self.assertEqual(a.add(110), a.add(92))
        self.assertEqual(a.add(121), 242)
        rows = a.run([242, 484, 1111, 12221, 196])
        self.assertEqual([list(map(int, row)) for row in rows], [
            [1, 1, 1, 1, 0, 0, 0, 0],
            [1, 1, 0, 2, 0, 0, 0, 0],
            [0, 1, 0, 1, 1, 0, 0, 1],
            [0, 2, 0, 2, 1, 0, 0, 1],
            [0]*8,
        ])

    def test_witnesses(self):
        rows = json.loads(a.REPORT.read_text())["witnesses"]
        self.assertEqual(a.witnesses([r["width"] for r in rows]), rows)
        for row in a.witnesses(range(4, 110)):
            n = row["width"]
            self.assertEqual(row["same"], a.ancestry.maximum(n) - int(n >= 9 and n%6 == 3))
            self.assertEqual(row["shorter"], 1 << ((n-3)//2))
        for bad in ("0", "-7", "0009", "ae", "90x"):
            with self.assertRaises(ValueError):
                a.run([bad])

    def test_proof(self):
        report = json.loads(a.LEAN.read_text())
        self.assertEqual(report["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(report["wrong_proof_rejected_by_both"], a.KEYS[0])
        self.assertEqual(set(report["inputs"]), {"formal/"+m+".lean" for m in a.MODULES})
        for path, digest in report["inputs"].items():
            self.assertEqual(a.proof_replay.replay.digest(a.ROOT/path), digest)
        self.assertEqual([s.split()[1] for s in report["statements"]
                          if s.startswith("theorem ")], a.KEYS)
