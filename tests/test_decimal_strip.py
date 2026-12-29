from hashlib import sha256
import json
import subprocess
import unittest

from scripts import decimal_strip as s


class DecimalStripTest(unittest.TestCase):
    def test_examples(self):
        report = s.report(True)
        self.assertEqual(report, json.loads(s.REPORT.read_text()))
        self.assertEqual([row["alternatives"] for row in report["survey"]], [2650, 56])
        self.assertEqual([row["unit_changes"] for row in report["survey"]], [1372, 56])
        self.assertEqual(report["palindrome_times"], [42, 13])
        for row in report["orbit196"]:
            self.assertEqual(s.orbit(196, row["time"]), row["x"])
            self.assertEqual(row["x"]+row["delta"], row["y"])

    def test_ordinary_and_growth(self):
        for w in (2, 3, 4):
            seen = {}
            for x in range(10**(w-1), 10**w):
                y = s.step(x)
                gain = len(str(y)) > w
                key = s.history(x, s.even(w), 6 if gain else 9)
                value = s.step(y) if gain else y
                self.assertEqual(seen.setdefault(key, value), value)
        for x, y, n in ((99290001, 99390001, 5), (15030000, 15130000, 8)):
            self.assertEqual(s.history(x, s.even(8), n), s.history(y, s.even(8), n))
            self.assertNotEqual(s.orbit(x, 2), s.orbit(y, 2))

    def test_edges(self):
        self.assertEqual(s.even(2), (0, 2))
        self.assertEqual(s.even(9), (0, 2, 4, 6))
        with self.assertRaises(ValueError):
            s.reading(196, (2, 4))
        with self.assertRaises(ValueError):
            s.example(99290001, 99390001, None, 6)
        with self.assertRaises(ValueError):
            list(s.alternatives(196, 0, 4))
        for opt, value in (("--survey", "0"), ("--survey", "1x"), ("--bad", "6")):
            with self.assertRaises(subprocess.CalledProcessError):
                subprocess.run([s.ENGINE, opt, value], check=True, capture_output=True)

    def test_formal(self):
        data = json.loads(s.LEAN.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(data["wrong_proof_rejected_by_both"], s.KEYS[0])
        self.assertEqual(set(data["inputs"]), {"formal/"+m+".lean" for m in s.MODULES})
        for key in s.KEYS:
            self.assertTrue(any(line.startswith("theorem "+key+" ") for line in data["statements"]),
                            key)
        for path, digest in data["inputs"].items():
            self.assertEqual(sha256((s.ROOT/path).read_bytes()).hexdigest(), digest, path)
