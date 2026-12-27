"""Shifts with a nonempty set of intermediate palindromes."""
from collections import Counter
import json
import re
import unittest

from scripts import shift_visits as sv


class VisitTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(sv.REPORT.read_text())
        cls.rows = cls.report["rows"]

    def test_positive_table(self):
        r = sv.verify(self.rows, self.report["work"])
        self.assertEqual(json.loads(json.dumps(r)), self.report)
        self.assertEqual(r["visits"], [(1, 60), (2, 6), (3, 2), (4, 2), (5, 1), (7, 1), (9, 1)])
        self.assertEqual(sv.jobs(1_000_000), 171125648)

    def test_short_words(self):
        # The overflow digit of b*x forces a leading one. Explicitly
        # enumerate all such words for a check independent of either graph.
        for b in (3, 4, 5, 8, 12, 17):
            actual = Counter()
            for d in range(1, 6):
                for x in range(b**(d-1), 2*b**(d-1)):
                    y = x
                    if y == sv.reverse(b, y):
                        continue
                    visits = []
                    for p in range(1, b.bit_length()+1):
                        y += sv.reverse(b, y)
                        if y == b*x and visits:
                            actual[p, tuple(visits), d] += 1
                        if y >= b*x:
                            break
                        if y == sv.reverse(b, y):
                            visits.append(p)
            expected = {(a["delay"], tuple(a["times"]), d): n for a in self.rows
                        if a["base"] == b for d, n in a["counts"] if d <= 5}
            self.assertEqual(actual, expected)

    def test_masks(self):
        for upper in (3, 16, 77, 129):
            self.assertEqual(sv.jobs(upper),
                             sum(p-1 for b in range(3, upper+1) for p in range(2, 16)
                                 if 2**(p-1) <= b and b != 2**p))
        for p in range(2, 10):
            for mask in range(1 << (p-1)):
                self.assertEqual(mask, sv.bitset(p, sv.times(p, mask)))

    def test_exceptional_widths(self):
        records = {tuple(r["times"]): r for r in self.rows if r["base"] == 125985}
        self.assertEqual({h: len(a["digits"]) for h, a in records.items()},
                         {(1,): 10, (1, 2): 9, (2,): 166})
        row = records[2,]["counts"]
        self.assertEqual(row[:4], [[166, 3], [169, 12], [173, 1], [176, 3]])
        self.assertEqual([d for d, _ in row[4:]], list(range(178, 332)))
        self.assertEqual(row[-1][1], 48125977461)

    def test_witnesses(self):
        txt = (sv.ROOT/"formal/VisitWitnesses.lean").read_text()
        words = {name: int(x) for name, x in re.findall(r"def (n[123]) : Nat :=\s+(\d+)", txt)}
        self.assertLess(words["n1"], words["n2"])
        self.assertLess(words["n2"], words["n3"])
        rows = []
        for a in self.rows:
            x = 0
            for v in a["digits"]:
                x = a["base"]*x + v
            rows.append((a["base"], a["delay"], len(a["digits"]),
                         sum(1 << i for i in a["times"]), x))
        for name in ("n2", "n3"):
            x = words[name]
            rows.append((125985, 5, 166, 4, x))
            ds = []
            while x:
                x, d = divmod(x, 125985)
                ds.append(d)
            self.assertEqual(len(ds), 166)
            self.assertEqual(sv.check_word(125985, 5, ds[::-1]), (2,))
        expected = []
        for line in txt.splitlines():
            if line.startswith("    (") and line[5].isdigit():
                *nums, n = line.strip(" (),").split(", ")
                expected.append((*map(int, nums), words[n] if n in words else int(n)))
        self.assertEqual(expected, rows)

    def test_kernels(self):
        proof = json.loads(sv.LEAN.read_text())
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(proof["wrong_proof_rejected_by_both"], sv.KEYS[0])
        for name in sv.KEYS:
            self.assertIn("theorem "+name, "\n".join(proof["statements"]))

    def test_reject_corrupt(self):
        with self.assertRaises(ValueError):
            sv.parse_scan("S 17 3 1 5 1 0 3 9 2\nZ 171125648 1 0 0")
        with self.assertRaises(ValueError):
            sv.parse_scan("W 17 3 1 5\nZ 171125647 1 0", True)
        with self.assertRaises(ValueError):
            sv.check_counts(17, 3, 1, {1}, {(1,): {"counts": [[5, 2]], "digits": [0]*5}})


if __name__ == "__main__":
    unittest.main()
