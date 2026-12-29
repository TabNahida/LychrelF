from hashlib import sha256
import json
import unittest

from scripts import decimal_surge as s


class DecimalSurgeTest(unittest.TestCase):
    def test_table(self):
        rows = s.read_table()
        values = s.potential(rows)
        self.assertEqual(values["states"], 18*19**3)
        self.assertEqual(values["transitions"], 4*values["states"])
        self.assertEqual(values["maximum"], 6)
        adjusted = ["0"*19**3]*18
        with self.assertRaisesRegex(ValueError, "motion bound"):
            s.potential(adjusted)

    def test_threshold(self):
        for n in range(1, 351):
            self.assertEqual(s.best(n), max((k for k in range(11, n+1) if s.fits(n, k)),
                                            default=0))
        for t in (2, 3, 8, 100, 10**33):
            self.assertTrue(s.fits(25*t**5, max(11, t**3)))
        self.assertFalse(s.fits(10**12, 10))

    def test_sample(self):
        data = s.report()
        self.assertEqual(data, json.loads(s.REPORT.read_text()))
        self.assertTrue(any(r["charges"] > r["new_windows"] > r["first_windows"] > 0
                            for r in data["samples"]))
        self.assertEqual(s.best(10**10)-3, 146865)
        self.assertEqual(s.best(10**12)-3, 2327676)
        r, t = data["scales"][1:3]
        self.assertLess(r["cubic_bits"], r["square_bits"])
        self.assertGreater(t["cubic_bits"], t["square_bits"])
        with self.assertRaisesRegex(ValueError, "sample size"):
            s.sample("196", 20)

    def test_formal(self):
        data = json.loads(s.LEAN.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(data["wrong_proof_rejected_by_both"], "DecimalSurge.three_fifths")
        self.assertEqual(set(data["inputs"]), {"formal/"+m+".lean" for m in s.MODULES})
        for key in s.KEYS:
            self.assertTrue(any(line.startswith("theorem "+key+" ") for line in data["statements"]),
                            key)
        for path, digest in data["inputs"].items():
            self.assertEqual(sha256((s.ROOT/path).read_bytes()).hexdigest(), digest, path)
