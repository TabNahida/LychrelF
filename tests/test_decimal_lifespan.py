from hashlib import sha256
import json
import unittest

from scripts import decimal_lifespan as s


class DecimalLifespanTest(unittest.TestCase):
    def test_exact_test(self):
        for n in (*range(735, 1850, 30), 10**4, 10**5):
            self.assertEqual(s.best(n), max((k for k in range(15, n)
                                              if (148*k)**25*(k-14)**14 < (3*n)**25), default=0))
        k = 3**25+14
        n = 148*k*3**13
        self.assertFalse(s.fits(n, k))
        self.assertEqual(s.best(n), k-1)
        self.assertEqual(s.best(n+1), k)
        for u in (2, 3, 10, 18, 10**20):
            self.assertTrue(s.fits(50*u**39, u**25))

    def test_rounding(self):
        for k in range(5, 201):
            horizon = 3*k//7
            d = s.knee(k)
            self.assertLessEqual(30*(k-d), 49*horizon)
            self.assertLessEqual(10*(d-4), 3*(k-4))
            for z in range(3*(k-d)):
                j, m = z//7, k-1-z//3
                self.assertLessEqual(s.cut(k, j), m)
                self.assertLessEqual(10*(m+1-d), 7*(m-j))
            for r in range(k):
                for j in range(horizon-s.prior.delay(r)):
                    h = horizon-s.prior.delay(r)-j
                    pad = 4 if h == 1 else 2*h//3+2
                    space = r+pad+5*h//3+5
                    self.assertLessEqual(space, 10+s.cut(k, j))
                    self.assertLess(space, 10+k)

    def test_collision(self):
        birth = (24, 6, 4, 18, [18-r for r in range(19)])
        marks, total, pending, _, _ = s.match([birth], 18)
        self.assertTrue(0 < pending <= total)
        self.assertTrue(any(t >= 0 for t, _ in marks))
        with self.assertRaisesRegex(ValueError, "overlapping marks"):
            s.match([birth, (25, *birth[1:])], 18)
        with self.assertRaisesRegex(ValueError, "sample size"):
            s.sample("196", 30)

    def test_report(self):
        data = json.loads(s.REPORT.read_text())
        self.assertEqual(s.report(), data)
        radii = json.loads(s.radii.REPORT.read_text())
        for row, other in zip(data["samples"], radii["samples"], strict=True):
            self.assertEqual(row["seed"], other["seed"])
            self.assertEqual(row["newborn_windows"], other["new_windows"])
            self.assertEqual(row["full"]+row["matched"], row["marks"])
        self.assertTrue(any(r["starts"] > 1 for r in data["samples"]))
        self.assertTrue(any(0 < r["matched"] < r["debits"] for r in data["samples"]))
        self.assertEqual(s.best(10**12)-3, 4045399)
        self.assertGreater(s.radii.best(10**4), s.best(10**4))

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
