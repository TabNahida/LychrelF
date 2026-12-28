"""Independent finite checks for the twelve-step peak-depth bound."""
from collections import defaultdict
from itertools import product
import json
import unittest

from scripts import decimal_peaks as p


class Peaks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ex = p.f.t.Exterior()
        cls.table = p.c.frames(cls.ex)
        cls.data = json.loads(p.REPORT.read_text())

    def test_examples(self):
        examples = self.data["examples"]
        self.assertEqual(p.extremal(self.ex), examples)
        program, names = p.program(examples)
        self.assertEqual(len(names), 5)
        self.assertEqual(program, (p.ROOT/"formal/DecimalPeakExamples.lean").read_text())
        for row, bounds in zip(examples, [(0, 0), (3, 3), (4, 9), (6, 6), (8, 8)], strict=True):
            x = int(row["start"])
            high, low = [], []
            for s, d in zip(row["sums"], row["digits"], strict=True):
                a = str(x)
                for _ in range(12):
                    self.assertNotEqual(str(x), str(x)[::-1])
                    x += int(str(x)[::-1])
                b = str(x)
                self.assertEqual(len(b), len(a)+3)
                k = len(a)//2
                left = [(int(a[j]), int(a[-1-j])) for j in range(k)]
                right = [(int(b[j]), int(b[-1-j])) for j in range(k)]
                self.assertEqual(left[:d], right[:d])
                self.assertTrue(d == k or left[d] != right[d])
                self.assertEqual(list(map(sum, left[:s])), list(map(sum, right[:s])))
                self.assertTrue(s == k or sum(left[s]) != sum(right[s]))
                self.assertTrue(71 <= d <= s <= k)
                high.append(s)
                low.append(d)
            self.assertEqual(tuple(3*row["width"]-5*max(v)-min(v) for v in (high, low)), bounds)

    def test_exterior(self):
        entries, _, _ = p.f.outside(self.ex)
        text, counts = p.terminals(self.ex, entries)
        data = self.data["large"]
        self.assertEqual(counts, data["terminal_counts"])
        self.assertEqual(len(set(text.splitlines())), 300)
        for m, lengths in enumerate(data["early"]):
            tips = p.short_targets(self.ex, entries, m)
            self.assertEqual(len(tips), lengths[0])
            self.assertEqual(lengths[-1], 0)
            self.assertLess(len(lengths), 14)
        self.assertEqual(data["trials"], [720924, 260253564])
        self.assertEqual(data["trials"][0]*19**2, sum(map(sum, data["durations"])))
        self.assertEqual(sum(r[1] for r in data["durations"]), data["cases"])
        self.assertEqual(data["backwards"][0], data["cases"])
        self.assertEqual(data["backwards"][13], 0)
        for count, row in zip(data["backwards"][9:13], data["boundary"], strict=True):
            self.assertEqual(sum(row), count)

    def test_small_predecessors(self):
        for index, (a, b, q) in enumerate(self.table):
            d, i = divmod(index, 4)
            u = p.e.pack("H" if i == 3 else "O", a, b)
            for m in range(5):
                expected = defaultdict(set)
                for pairs in product(range(19), repeat=m//2):
                    for mid in range(10 if m%2 else 1):
                        s = p.f.dl.sample(pairs, str(mid) if m%2 else "")
                        x = int(s or 0)
                        y = x+int(s[::-1] or 0)+a*10**m+b
                        width = m+int(i == 3)
                        dest = p.advance(self.table, (d, i, p.paired(s)))
                        if 0 <= y < 10**width:
                            out = p.paired(str(y).zfill(width) if width else "")
                            expected[out].add(p.paired(s))
                            self.assertEqual(dest, ((d+3*(i == 3))%9, (i+1)%4, out))
                        else:
                            self.assertIsNone(dest)
                for word, origins in expected.items():
                    self.assertEqual(set(p.predecessors(word, m, u)), origins)

    def test_short_census(self):
        data = self.data["small"]
        self.assertEqual(data["profiles"], 406975)
        base = json.loads(p.f.REPORT.read_text())["survival"]
        actual = {(i, m): [n, s, d] for i, m, n, s, d in data["rows"]}
        for lo, hi, threshold, depth in p.PLAN:
            self.assertTrue(not depth or 2*depth+2 <= lo)
            for m in range(lo, hi+1):
                for r in range(threshold, p.f.LIMIT+1):
                    if r == 2 and m > 9 or r == 3 and m > 10:
                        continue
                    self.assertEqual(actual.get((r, m), [0])[0], base[m][r-2])
        for i, m, n, s, d in data["rows"]:
            j = min(i, 4)-2
            self.assertGreaterEqual(s, (3, 4, 8)[j])
            self.assertGreaterEqual(d, (3, 6, 8)[j])

    def test_parser(self):
        # Even identical counts cannot justify a repeated record or a missing trial.
        with self.assertRaises(ValueError):
            p.parse("F 1 0 1 13\nF 1 0 1 13\n")
        with self.assertRaises(ValueError):
            p.parse("B 2 1\nP 1 8 7\nT 1 361\nD 8 360 0\n")
