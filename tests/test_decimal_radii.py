from hashlib import sha256
import json
import unittest

from scripts import decimal_radii as s


class DecimalRadiiTest(unittest.TestCase):
    def test_threshold(self):
        for n in (*range(580, 1800, 15), 10**4, 10**5):
            self.assertEqual(s.best(n), max((k for k in range(14, n)
                                              if (128*k)**12*(k-13)**7 < (3*n)**12), default=0))
        k = 3**12+13
        n = 128*k*3**6
        self.assertFalse(s.fits(n, k))
        self.assertEqual(s.best(n), k-1)
        self.assertEqual(s.best(n+1), k)
        for u in (2, 3, 10, 18, 10**20):
            self.assertTrue(s.fits(43*u**19, u**12))

    def test_comparisons(self):
        c = s.tangent()
        for u in (*range(1, 27), 128, 1024):
            self.assertEqual(sum(v*u**i for i, v in enumerate(c)),
                             (12*u+7)**12-12**12*u**5*(u+1)**7)
        for k in range(8, 201):
            self.assertLessEqual(2*(s.half(k)-3), k-3)
            self.assertLessEqual(7*(s.prior.delay(k)-3), 3*(k-3))
            for j in range(3*k):
                z, h = j//3, j//7+1
                i = max(z, k-z)
                self.assertGreaterEqual(h+s.prior.delay(i), s.prior.delay(k))
                self.assertGreaterEqual(10+i-(2*h//3+2)-(5*h//3+5), i-z)

    def test_shared_slots(self):
        events = [(12, 6, 31, i) for i in range(5, 19)]
        marks, fixed = s.count_marks(events, 18)
        self.assertEqual(len(marks), fixed)
        partial, fixed = s.count_marks(events[:-1], 18)
        self.assertTrue(partial.keys() <= marks.keys())
        self.assertGreater(len(partial), 0)
        self.assertEqual(fixed, 0)
        with self.assertRaisesRegex(ValueError, "collision"):
            s.count_marks(events+[(13, 6, 31, 17)], 18)

    def test_report(self):
        saved = json.loads(s.REPORT.read_text())
        self.assertEqual(s.report(), saved)
        for row in saved["samples"]:
            old = s.prior.sample(row["seed"], row["columns"])
            self.assertEqual(row["fixed_marks"], old["marks"])
            self.assertEqual(row["new_windows"], old["new_windows"])
            self.assertGreaterEqual(row["variable_marks"], old["marks"])
        self.assertEqual(s.best(10**12)-3, 3543381)
        for row in saved["scales"]:
            self.assertGreater(row["twelve_nineteenths"], row["five_eighths"])
        with self.assertRaisesRegex(ValueError, "sample size"):
            s.sample("196", 20)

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
