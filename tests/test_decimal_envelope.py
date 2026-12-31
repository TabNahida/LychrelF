from fractions import Fraction
from hashlib import sha256
import json
import unittest

from scripts import decimal_envelope as s


def independent(n, b, k):
    if not 15 <= k < n:
        return False
    scale = k-10
    constant = 11*b*k+((k-10)*10//7)*n
    cap = Fraction(n*(2*b-n+1), 2)
    while True:
        if constant+(4*b+1)*scale*k < cap:
            return True
        if scale <= 5:
            return False
        scale = max(5, (scale*3+23)//10)
        cap = cap*51/100


class DecimalEnvelopeTest(unittest.TestCase):
    def test_threshold(self):
        for n in (57, 628, 947, 1241, 3102):
            for b in (n//2, n, 2*n, 5*n):
                expect = max((k for k in range(15, n) if independent(n, b, k)), default=0)
                self.assertEqual(s.best(n, b), expect)
        self.assertEqual(s.best(10**12, 2*10**12)-3, 6724387)
        self.assertEqual(s.witness(10**12, 2*10**12, 6724390), (11, 14))
        self.assertEqual(s.best(10**12, 10**12)-3, 5075295)
        with self.assertRaises(ValueError):
            s.best(-1, 0)

    def test_budget(self):
        self.assertIsNone(s.minimum_budget(16, 15))
        for n in (945, 1536, 1667):
            for k in range(15, 35):
                b = s.minimum_budget(n, k)
                if b is None:
                    self.assertFalse(independent(n, 10**30, k))
                else:
                    self.assertFalse(independent(n, b-1, k))
                    self.assertTrue(independent(n, b, k))
        with self.assertRaises(ValueError):
            s.minimum_budget(34, 34)

    def test_geometric(self):
        for d in range(1, 130):
            k = 5*10**d//3**d
            n = (350*1000**d+153**d-1)//153**d
            self.assertLessEqual(70*100**d*k, 51**d*n)
            self.assertTrue(independent(n, 2*n, k))
            self.assertIsNotNone(s.witness(n, 2*n, k))

    def test_windows(self):
        for k in (15, 16, 19, 23, 29, 35):
            need = s.least_length(k)
            self.assertEqual(need["exponent"], k-3)
            for length in (need["length"]-1, need["length"]):
                best = s.interval(length, k)
                t = (length-9)//4
                feasible = any(independent(n, t-2*n, k) for n in range(k+1, t//2+1))
                self.assertEqual(best is not None, feasible)
                self.assertEqual(feasible, length == need["length"])
        self.assertIsNone(s.by_length(9836))
        self.assertEqual(s.by_length(9837)["exponent"], 12)
        for row in s.windows()["examples"]:
            n, b, k, limit = row["columns"], row["gains"], row["exponent"]+3, row["limit"]
            self.assertTrue(independent(n, b, k))
            self.assertLessEqual(8*n+4*b+9, limit)
            self.assertIsNone(s.interval(limit, k+1))
            self.assertLessEqual(8*(row["square"]+3)**2+25, limit)
            self.assertGreater(8*(row["square"]+4)**2+25, limit)
        self.assertEqual(s.least_length(1003)["length"], 17_347_413)
        self.assertEqual(s.windows()["short"]["guaranteed_steps"], 75_294_447)

    def test_report(self):
        report = json.loads(s.REPORT.read_text())
        self.assertEqual(s.report(), report)
        for row in report["scales"]:
            n = row["columns"]
            for q in row["guarantees"]:
                k = q["exponent"]+3
                self.assertTrue(independent(n, q["gains"], k))
                self.assertFalse(independent(n, q["gains"], k+1))
                self.assertLessEqual(q["least_budget"], q["gains"])
        with self.assertRaises(ValueError):
            s.sample("196", 25)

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
