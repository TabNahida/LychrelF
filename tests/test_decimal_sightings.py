"""Small independent checks for the decimal 51-step exception."""
from hashlib import sha256
from itertools import product
import json
import unittest

from scripts import decimal_sightings as d
from scripts.return_seeds import step


class DecimalSightings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.r = json.loads(d.REPORT.read_text())
        cls.cases = cls.r["cases"]
        cls.outside = list(d.pairs(cls.cases, cls.r["trace"]))

    def test_scan(self):
        self.assertEqual(self.r["data_sha256"], sha256(d.DATA.read_bytes()).hexdigest())
        self.assertEqual(self.r["widths_sha256"], sha256(d.WIDTHS.read_bytes()).hexdigest())
        group, paths = [], {}
        for line in d.DATA.read_text().splitlines():
            group.append(line)
            if line.startswith("D "):
                p = int(line.split()[1])
                frontier, stats = d.parse(group, p)
                record = self.r["scans"][p-48]
                self.assertEqual(record | stats, record)
                if frontier:
                    paths[p] = len(frontier)
                if p in (56, 57):
                    profile, cases = d.ending(frontier)
                    self.assertFalse(cases)
                    self.assertEqual(record | profile, record)
                group = []
        self.assertEqual(group, [])
        self.assertEqual({51: 1456, 56: 2, 57: 14, 59: 271, 60: 164}, paths)
        self.assertEqual([t["steps"] for t in self.r["scans"] if t["marked"]], [51])
        self.assertEqual(sum(t["cycles"] for t in self.r["scans"]), 32167422642)
        self.assertEqual(sum(t["retained"] for t in self.r["scans"]), 33044807435)

    def test_open_rows(self):
        # Compare with the earlier forward walk on all two-step states.
        for a, b in product(range(26), repeat=2):
            row = bytes((a, b))
            s, w = d.label(row)
            if s == "00":
                continue
            cut = d.dp.unpack(s, w)
            self.assertEqual(row, d.e.encode(s, w))
            for j in range(3):
                self.assertEqual(d.opened(row, j, 2), d.dp.possible(s, cut, j, 2))
            self.assertEqual(d.allowed(row, False, 2), d.dp.possible(s, cut, None, 2))

    def test_parity(self):
        # A one-row closure of outer sums 1, 2, 5, 10 in the given order.
        row = d.e.encode("0001", "aaac")
        cut = d.e.encode("0001", "acad")
        self.assertEqual(d.parity(row, cut), 0b1010)
        with self.assertRaises(ValueError):
            d.parity(row, d.e.encode("0011", "aacd"))

    def test_completions(self):
        self.assertEqual(len(self.cases), 112)
        self.assertEqual(d.overlaps(self.cases, self.outside), self.r["short"])
        self.assertEqual(self.r["short"], {"overlaps": 66, "distinct": 18})
        total = sum(d.trials(j, n) for s, w, j in self.cases for n in range(13))
        self.assertEqual(total, 8121298192)
        counts = d.population(self.cases, self.outside, self.r["hits"])
        self.assertEqual(counts, self.r["counts"])
        self.assertEqual([c["digits"] for c in counts], [560034, 14080])
        self.assertEqual(counts[0]["sums"], 308728250231854524825600000)
        self.assertEqual(counts[1]["sums"], 316489325293867106304000000)
        self.assertEqual([g["mark"] for g in counts[0]["by_mark"]], [12, 13, 14, 34])
        self.assertEqual([g["mark"] for g in counts[1]["by_mark"]], [34])

    def test_decode(self):
        self.assertEqual(d.decode("-", 1, 0), ([], 0))
        self.assertEqual(d.decode("cs", 2, 3), ([2, 18], 173))
        self.assertEqual(d.decode("cs", 0, 3), ([2, 18], 91))
        for word, j, n in [("b", 1, 1), ("b", 0, 2), ("t", 1, 2), ("a", 1, 0)]:
            with self.assertRaises(ValueError):
                d.decode(word, j, n)

    def test_all_widths(self):
        self.assertEqual(d.table(), d.LEAN.read_text())
        self.assertEqual(len(list(d.examples())), 85)
        for n in (67, 68, 69, 151, 152, 153, 196, 1000):
            s = x = d.width_example(n)
            self.assertEqual(len(s), n)
            # Use column addition here, independent of integer reversal.
            for i in range(52):
                self.assertEqual(x == x[::-1], i == (34 if n == 68 else 12))
                if i < 51:
                    x = "".join(map(str, step(10, tuple(map(int, x)))))
            self.assertEqual((s[:28], s[-28:]), (x[:28], x[-28:]))
        with self.assertRaises(ValueError):
            d.width_example(66)
        report = json.loads(d.PROOF.read_text())
        self.assertIn("DecimalReturn51.all_widths", report["theorems"])
        for p, h in report["inputs"].items():
            self.assertEqual(sha256((d.ROOT/p).read_bytes()).hexdigest(), h)


if __name__ == "__main__":
    unittest.main()
