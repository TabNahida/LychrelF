"""Independent digit and certificate checks for the quarter growth bound."""
from hashlib import sha256
import json
import unittest

from scripts import decimal_quarter as q


class QuarterTests(unittest.TestCase):
    def test_reconstruction(self):
        report = json.loads(q.REPORT.read_text())
        self.assertEqual(report, q.compute())
        self.assertEqual(report["certificate"]["edges"], 12996)
        self.assertEqual(report["screen"][-1], [2, 18, 6, 0, 0])
        self.assertEqual(sum(row[4] for row in report["screen"]), 1)

    def test_bad_table(self):
        lines = q.rows(q.TABLE.read_text())
        lines[4] = lines[4][:-1]+format(1 ^ int(lines[4][-1], 16), "x")
        with self.assertRaisesRegex(ValueError, "reachability"):
            q.verify_rows(lines)
        with self.assertRaisesRegex(ValueError, "missing"):
            q.rows(q.TABLE.read_text().replace("| 8 =>", "| 9 =>"))

    @unittest.skipUnless(q.ENGINE.is_file(), "build decimal_quarter first")
    def test_cpp(self):
        self.assertEqual(q.compute(True), json.loads(q.REPORT.read_text()))

    def test_digits(self):
        for start in (*range(1, 512), 10000, 9999991, 12308912899, 10**70+91):
            length, total, x = len(str(start)), 0, start
            def sums(n):
                s = str(n)
                return tuple(int(i)+int(j) for i, j in zip(s+"000", s[::-1]+"000"))[:3]
            first = sums(x)[0]
            for step in range(1, 37):
                y = x+int(str(x)[::-1])
                a, b = sums(x), sums(y)
                growth = len(str(y))-len(str(x))
                fee = 4*growth-1+q.PRICE[a[0]]-q.PRICE[b[0]]
                self.assertIn((b, growth, fee), [q.image(a, h) for h in range(2)])
                total += fee
                self.assertEqual(4*(len(str(y))-length)+q.PRICE[first],
                                 step+total+q.PRICE[b[0]])
                self.assertGreaterEqual(4*(len(str(y))-length)+4, step)
                x = y

    def test_sharp(self):
        x = 10000
        for _ in range(4):
            x += int(str(x)[::-1])
        self.assertEqual(len(str(x)), 5)
        records = [m["charges"] for m in q.examples()]
        self.assertEqual([z.strip("0") for z in records[:4]], ["", "3", "1001001", "23"])
        for z in records[4:]:
            self.assertEqual(sum(map(int, z)), 4)
            self.assertEqual(min(len(z)-len(z.lstrip("0")), len(z)-len(z.rstrip("0"))), 8)

    def test_lean(self):
        data = json.loads(q.LEAN.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertIn(data["wrong_proof_rejected_by_both"], q.KEYS)
        for key in q.KEYS:
            self.assertTrue(any(s.startswith("theorem "+key+" ") for s in data["statements"]), key)
        self.assertEqual(set(data["inputs"]), {"formal/"+m+".lean" for m in q.MODULES})
        for path, digest in data["inputs"].items():
            self.assertEqual(sha256((q.ROOT/path).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
