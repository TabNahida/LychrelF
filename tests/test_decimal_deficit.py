"""Near-half growth, phase alignment, and independent checks of local payments."""
from copy import deepcopy
from hashlib import sha256
import json
import unittest

from scripts import decimal_deficit as d


class DeficitTests(unittest.TestCase):
    def test_balance_and_thresholds(self):
        self.assertEqual(len(d.payments()), 6)
        for x in (1, 2, 9, 23, 98, 196, 8300, 902110009, 10**100+1):
            d.test_example(x, 80)
        for x in (8300, 300169):
            self.assertEqual(d.test_example(x), [0]*11+[1])
        for x in range(1, 1250):
            charges = d.test_example(x)
            if not any(charges):
                self.assertIn(d.outer(x), (8, 17))
            y = str(x+int(str(x)[::-1]))
            if y == y[::-1]:
                self.assertGreater(sum(charges), 0)

    def test_windows(self):
        obj = json.loads(d.PLAN.read_text())
        report = json.loads(d.REPORT.read_text())
        self.assertEqual(report, d.compute(1, False))
        self.assertEqual(len(d.jobs(obj)), 55)
        self.assertEqual(obj["21"][:3], [414, 540, 34])
        self.assertEqual(obj["121"][:3], [120, 121, 13])
        self.assertEqual(report["short"], ["0000111", "001010101", "00010010111"])
        self.assertEqual(report["middle_bound"], 981)
        for v in ("21", "23", "121"):
            plan = deepcopy(obj)
            if v == "23":
                del plan[v]
            else:
                plan[v][1] += 1
            with self.assertRaises(ValueError):
                d.jobs(plan)

    def test_phases(self):
        data = json.loads(d.PLAN.read_text())
        for p in range(13, 800, 2):
            w = d.word(p)
            self.assertEqual(p-2*w.count("1"), 1)
            self.assertEqual((w+w[:1]).count("00"), 1)
            if p < 121:
                a, b, *_ = data[str(p)]
                centre = (a+p-1)//p*p
                self.assertLess((p-1)+centre+b, d.LIMIT)
                self.assertGreaterEqual(centre-a, 0)
                self.assertEqual((w*100)[centre-a:centre+b+1],
                                 "".join(w[i%p] for i in range(-a, b+1)))
            else:
                self.assertEqual((w*3)[p-120:p+122], "01"*60+"0"+"01"*60+"0")
        with self.assertRaises(ValueError):
            d.word(12)

    def test_lean(self):
        data = json.loads(d.LEAN.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertIn(data["wrong_proof_rejected_by_both"], d.KEYS)
        for key in d.KEYS:
            self.assertTrue(any(s.startswith("theorem "+key+" ") for s in data["statements"]))
        self.assertEqual(set(data["inputs"]), {"formal/"+m+".lean" for m in d.MODULES})
        for path, digest in data["inputs"].items():
            self.assertEqual(sha256((d.ROOT/path).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
