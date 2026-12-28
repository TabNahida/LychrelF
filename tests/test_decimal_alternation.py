"""Decimal palindrome records for alternating width gains."""
from collections import Counter
from hashlib import sha256
import json
import re
import unittest

from scripts import decimal_alternation as a
from scripts.return_seeds import step


class DecimalAlternation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = a.DATA.read_text()
        cls.counts = a.parse(cls.data)
        cls.saved = json.loads(a.REPORT.read_text())
        cls.rows = {(r["steps"], r["last"], r["mask"]): r for r in cls.saved["patterns"]}

    def test_exhaustion(self):
        self.assertEqual(a.verify(self.data), self.saved)
        self.assertEqual(len(self.rows), 114)
        for p, n in enumerate([4, 6, 8, 11, 15, 18, 21, 16, 15], 1):
            self.assertEqual(sum(q == p for q, g, m in self.rows), n)
        self.assertEqual(sum(18 in row["missing"] for row in self.rows.values()), 6)
        self.assertFalse(any(19 in row["missing"] for row in self.rows.values()))
        self.assertEqual(self.rows[9, 0, 69]["missing"], [1, 2, 4, 5, 8])
        self.assertEqual(self.rows[7, 0, 67]["least"], "10000497207")
        self.assertEqual(self.rows[8, 1, 128]["least"], "1003137")
        self.assertEqual({m for p, g, m in self.rows if p == 9 and g == 1}, {0, 2, 8, 32, 34})
        self.assertEqual({m for p, g, m in self.rows if p == 9 and g == 0},
                         {0, 1, 4, 5, 16, 17, 64, 65, 68, 69})

    def test_counts(self):
        # No division into sum profiles. Count the integers themselves.
        for n in range(1, 6):
            total, least = Counter(), {}
            for x in range(10**(n-1), 10**n):
                for k in a.visits(str(x)):
                    total[k] += 1
                    least.setdefault(k, str(x))
            expected = {k: v[n][1] for k, v in self.counts.items() if n in v}
            self.assertEqual(dict(total), expected)
            self.assertEqual(least, {k: v[n][0] for k, v in self.counts.items() if n in v})

    def test_examples(self):
        for (p, g, m), row in self.rows.items():
            for n in [*range(1, 28), 100]:
                if n in row["missing"]:
                    with self.assertRaises(ValueError):
                        a.example(row, n)
                    continue
                x = tuple(map(int, a.example(row, n)))
                self.assertEqual(len(x), n)
                record = 0
                for t in range(1, p+1):
                    y = step(10, x)
                    self.assertEqual(len(y)-len(x), (g+p-t) % 2)
                    record = 2*record+int(y == y[::-1])
                    x = y
                self.assertEqual(record, m)

    def test_lean(self):
        data = json.loads(a.PROOF.read_text())
        self.assertEqual(a.NAMES, data["theorems"])
        self.assertEqual(a.NAMES[0], data["wrong_proof_rejected_by_both"])
        for f, h in data["inputs"].items():
            self.assertEqual(sha256((a.ROOT/f).read_bytes()).hexdigest(), h)
        # The formal existence witnesses also attain the numerical minima.
        code = (a.ROOT/"formal/DecimalAlternation.lean").read_text()
        choices = re.findall(r"^  \| (\d+), (\d+) => (\[.*\])$", code, re.M)
        self.assertEqual(len(choices), 18)
        for p, g, starts in choices:
            self.assertEqual(json.loads(starts), [int(self.rows[k]["least"]) for k in sorted(self.rows)
                                                 if k[:2] == (int(p), int(g))])

    def test_bad_counts(self):
        with self.assertRaises(ValueError):
            a.parse(self.data.replace("D 1 9 9", "D 1 9 8", 1))
        with self.assertRaises(ValueError):
            a.parse(self.data.split("D 13 ")[0])


if __name__ == "__main__":
    unittest.main()
