from hashlib import sha256
import json
import unittest

from scripts import decimal_renewal as s


class DecimalRenewalTest(unittest.TestCase):
    def test_threshold(self):
        for n in (*range(580, 1800, 9), 10**4, 10**5):
            self.assertEqual(s.best(n), max((k for k in range(14, n+1)
                                              if (128*k)**5*(k-13)**3 < (3*n)**5), default=0))
        self.assertFalse(s.fits(10**20, 13))
        self.assertFalse(s.fits(128*45*8//3, 45))  # equality, since 45-13 = 2**5
        for u in (2, 3, 8, 100, 10**33):
            self.assertTrue(s.fits(43*u**8, u**5))

    def test_coefficients(self):
        for sign in (-1, 1):
            coeff = s.coefficients(sign)
            for u in range(6, 21):
                self.assertEqual(sum(x*(u-6)**i for i, x in enumerate(coeff)),
                                 (100*u*u+sign*60*u-11)**5-100**5*u**7*(u+sign)**3)

    def test_small_orbits(self):
        data = s.report()
        self.assertEqual(data, json.loads(s.REPORT.read_text()))
        self.assertTrue(any(r["sampled_marks"] and r["nonzero_debits"] and r["debits"]
                            for r in data["samples"]))
        for row in data["samples"]:
            x, n = int(row["seed"]), row["columns"]
            peak = 0
            for t in range(10*n+1):
                digits = str(x)
                active = sum(pair not in ("00", "99")
                             for pair in (digits[i]+digits[-i-1] for i in range(n)))
                peak = max(peak, active)
                if t < 10*n:
                    x += int(digits[::-1])
            self.assertEqual((peak, len(str(x))-len(row["seed"])), (row["peak_active"], row["gains"]))
        self.assertEqual(s.best(10**10)-3, 170293)
        self.assertEqual(s.best(10**12)-3, 3028271)
        self.assertLess(s.best(10**6), s.old.best(10**6))
        self.assertGreater(s.best(10**9), s.old.best(10**9))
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
