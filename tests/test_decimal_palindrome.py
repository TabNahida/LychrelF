from copy import deepcopy
from hashlib import sha256
import json
from math import comb
import subprocess
import unittest

from scripts import decimal_palindrome as dp, decimal_spacing as spacing
from scripts.decimal_depth import unpack


BIN = dp.ROOT / "build/native"


class DecimalPalindrome(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(dp.REPORT.read_text())
        cls.claim = cls.data["conclusion"]

    def test_coverage(self):
        terms = dp.frontiers(self.data)
        self.assertEqual(len(terms), 367)
        self.assertEqual({(len(s), s.count("1")) for s, _, _, _ in terms}, {(40, 15), (46, 14)})
        for key, value in (("through", 46), ("terminals", self.data["terminals"][1:]),
                           ("schedules", 113398942)):
            with self.assertRaises(ValueError):
                dp.frontiers(dict(self.data, **{key: value}))
        broken = deepcopy(self.data)
        broken["scan"][-1]["inverse"]["height"] = 29
        with self.assertRaises(ValueError):
            dp.frontiers(broken)

    def test_middles(self):
        survivors = self.claim["surviving"]
        for e in survivors:
            v = unpack(e["bits"], e["state"])
            self.assertEqual(dp.encode(e["bits"], v), e["state"])
            h = self.claim["palindrome"][:27]
            self.assertEqual(dp.outer(e["bits"], v, h, e["mark"]), (e["high"], e["low"]))
            self.assertTrue(dp.no_overlap(dp.sums(e["high"], e["low"])))
        self.assertFalse(dp.no_overlap([2, 3, 2]))
        self.assertFalse(dp.no_overlap([3, 4, 4, 3]))
        self.assertTrue(dp.no_overlap([2, 3]))
        self.assertEqual(dp.least_and_count([15, 11, 7, 16], False), ("6207", "9799", 768))

    def test_actual_minima(self):
        x, y = self.claim["digit_minimum"], self.claim["sum_minimum"]
        self.assertEqual(len(x), 63)
        self.assertEqual(len(y), 63)
        self.assertEqual(dp.sums(x, x), dp.sums(y, y))
        self.assertEqual(dp.least_and_count(dp.sums(x, x)[:31], True)[2], 151662868624834560000000)
        self.assertNotEqual(x[:27], y[:27])
        for v in (x, y):
            for i in range(41):
                self.assertEqual(v == v[::-1], i == 27)
                if i == 27:
                    self.assertEqual(v, self.claim["palindrome"])
                if i == 40:
                    self.assertEqual(v, self.claim["last"])
                    self.assertEqual(v[:27], x[:27])
                    self.assertEqual(v[-27:], x[-27:])
                    self.assertNotEqual(dp.sums(v, v)[27], dp.sums(x, x)[27])
                v = spacing.add(v)
        record = json.loads(dp.LEAN.read_text())
        self.assertEqual(record["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(record["theorems"], dp.NAMES)
        for f, h in record["inputs"].items():
            self.assertEqual(sha256((dp.ROOT/f).read_bytes()).hexdigest(), h)

    def test_open_controls(self):
        s = "01"
        cut = unpack(s, "ac")
        self.assertTrue(dp.possible(s, cut, None, 0))
        for j in (None, 0, 1, 2):
            raw = set()
            for q, moves in dp.local(10, "O", cut[0]).items():
                for k, a, h, l in moves:
                    for _, z, h2, l2 in dp.local(10, "H", cut[1]).get(k, []):
                        if j == 0 and q % 2 or j == 1 and h != l or j == 2 and h2 != l2:
                            continue
                        raw.add((a, z))
            self.assertEqual(raw, set(dp.layer(s, cut, j)))

    @unittest.skipUnless((BIN/"decimal_middle").is_file(), "build decimal_middle")
    def test_native_middle(self):
        request = "".join(f"{e['bits']} {e['state']} 27 9\n" for e in self.claim["surviving"])
        self.assertEqual(subprocess.check_output([BIN/"decimal_middle"], input=request, text=True),
                         "9 1303210 0\n9 1303210 1 plhqo\n")
        self.assertEqual(subprocess.check_output([BIN/"decimal_middle"],
                                                 input=request.replace(" 27 9", " 27 10"),
                                                 text=True), "10 2476099 0\n"*2)
        self.assertNotEqual(subprocess.run([BIN/"decimal_middle"], input="00 aa 2 11\n",
                                           text=True, capture_output=True).returncode, 0)

    @unittest.skipUnless(all((BIN/p).exists() for p in ("decimal_palindrome", "audit_decimal_palindrome")),
                         "build both phase enumerators")
    def test_native_marker(self):
        for name in ("decimal_palindrome", "audit_decimal_palindrome"):
            text = subprocess.check_output([BIN/name], input="46 14\n", text=True)
            stats, ends = dp.parse(text, (46, 14))
            self.assertEqual(stats["height"], 27)
            self.assertEqual(ends, self.data["terminals"][-24:])


class Spacings(unittest.TestCase):
    def test_copies_and_prefix_code(self):
        self.assertEqual(spacing.verify(), json.loads(spacing.REPORT.read_text()))
        for gaps in ([68], [71, 70], [-1], [69, 67, 69]):
            with self.assertRaises(ValueError):
                spacing.build(0, gaps)
        for gaps in ([69, 70, 69], [100, 73, 71, 71, 73, 100], [69, 69, 80, 69, 69]):
            x = spacing.build(0, gaps)
            y = x
            for t in range(41):
                self.assertEqual(y, spacing.build(t, gaps))
                self.assertEqual(y == y[::-1], t == 27)
                y = spacing.add(y)

    def test_only_gap(self):
        entries = json.loads(spacing.REPORT.read_text())["fills"]
        words = spacing.examples(entries)
        self.assertEqual(list(words), list(range(65, 132)))
        self.assertEqual(spacing.table(words), spacing.SOURCE.read_text())
        for invalid in ((64, 0, 0), (90, 4, 0), (69, 3, 99999)):
            with self.assertRaises(ValueError):
                spacing.finite_word(*invalid)
        report = json.loads(spacing.LEAN.read_text())
        for path, digest in report["inputs"].items():
            self.assertEqual(sha256((dp.ROOT/path).read_bytes()).hexdigest(), digest)
        self.assertEqual(report["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(report["theorems"], ["DecimalLengths.all_widths"])

    @unittest.skipUnless((BIN/"decimal_fill").is_file(), "build decimal_fill")
    def test_native_fills(self):
        self.assertEqual(spacing.search(BIN), json.loads(spacing.REPORT.read_text())["fills"])

    def test_independent_counts(self):
        h, r, p = spacing.weights()
        for n in (63, 64, 131, 132, 200, 201, 211, 269, 270, 431, 1000, 3000):
            multiplicity = distinct = 0
            for k in range((n-63)//69+1):
                t = n-63-69*k
                j = k//2
                if k % 2:
                    count = comb(t//2+j, j)
                elif not j:
                    count = int(t == 0)
                else:
                    count = 0 if t % 2 else comb(t//2+j-1, j-1)
                distinct += count
                multiplicity += count * p**((k+1)//2) * (1 if k % 2 else r)
            self.assertEqual(spacing.counts(n),
                             dict(width=n, digits=multiplicity//h, sums=multiplicity//2,
                                  palindromes=distinct))
        self.assertEqual(spacing.counts(1000)["palindromes"], 84814248)


if __name__ == "__main__":
    unittest.main()
