"""Spacing, centre parity and synchronized decimal blocks."""
from functools import lru_cache
from hashlib import sha256
import json
from math import comb
import unittest

from scripts import decimal_separated as s


class Separated(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(s.REPORT.read_text())
        cls.d = cls.data["blocks"]

    def test_table(self):
        info = self.data["census"]
        self.assertEqual(info["words"], 846825858)
        self.assertEqual(info["largest"], 664)
        self.assertEqual(info["late_bounds"], {"46": 73, "47": 61})
        self.assertEqual(len(info["largest_exceptions"]), 40)
        self.assertEqual(info["source"], s.pairs.dd.db.digest(s.pairs.REPORT))
        self.assertEqual(self.d["profiles"], 120)
        self.assertEqual(self.d["pair_count"], 3201272698000)
        self.assertEqual(self.d["single_count"], 4807572)
        self.assertEqual(sum(self.d["counts"].values()), self.d["pair_count"])
        self.assertEqual(self.d["distinct"], [120, 120, 3, 3, 3, 2, 2, 2, 2, 1])
        self.assertEqual(self.d["common_value"], "93029256582717565303028")
        self.assertEqual(self.d["merge_step"], 9)

    def test_spacing(self):
        x = "196"
        for t in [0, 1, 2, 17, 100]:
            d = len(s.orbit(x, t)[-1])
            for reserve in (0, 1, 21):
                z = s.lift(x, d+len(x)+reserve, t)
                rows = s.orbit(z, t)
                for base, twin in zip(s.orbit(x, t), rows, strict=True):
                    self.assertEqual(int(twin), int(base)*(10**(d+reserve)+1))
            with self.assertRaises(ValueError):
                s.lift(x, d+len(x)-1, t)
        self.assertEqual(len(s.lift("196", 5000, 10)), 5000)

    def test_counts(self):
        c, k = self.d["pair_count"], self.d["single_count"]

        @lru_cache(None)
        def direct(n, mixed):
            result = k if n == 19 else 0
            if n >= 61:
                result += c
                if mixed and n % 2 == 0:
                    result += c*10**((n-38)//2)
                for d in range(42, (n-19)//2+1):
                    result += c*(1+int(mixed)*10**(d-19))*direct(n-2*d, mixed)
            return result

        for width in list(range(1, 280))+[1000]:
            self.assertEqual(s.count(width, self.d), direct(width, False))
            self.assertEqual(s.gap_count(width, self.d), direct(width, True))
        for label, fill in (("zero_gaps", False), ("zero_or_nine_gaps", True)):
            for n, value in self.data[label].items():
                self.assertEqual(value, direct(int(n), fill))
        self.assertGreater(self.data["zero_or_nine_gaps"]["1000"], 32*10**492)
        for n in (61, 62, 103, 145, 1000):
            self.assertEqual(sum(s.gap_count(n, self.d, q) for q in self.d["counts"]),
                             s.gap_count(n, self.d))

    def test_complementary(self):
        c, k = self.d["pair_count"], self.d["single_count"]
        self.assertLess(32*(10**8+32)**41*10**19, c*(10**8)**42)
        self.assertEqual(s.complementary(19, self.d), k)
        for length, v in self.data["all_nine_gaps"].items():
            self.assertEqual(s.complementary(int(length), self.d), v)
        for minimum, base in [(62, c*10**12), (103, c*k*10**23)]:
            self.assertEqual(s.complementary(minimum-2, self.d), 0)
            for j in [0, 1, 41, 42, 43, 81, 84, 126, 135, 310, 479, 912]:
                width = minimum+2*j
                ways = s.complementary(width, self.d)
                # Choose arbitrarily spaced additional pairs of blocks.
                direct = sum(comb(j-41*i, i)*c**i*10**(j-19*i) for i in range(j//42+1))
                self.assertEqual(ways, base*direct)
                self.assertLessEqual(ways, s.gap_count(width, self.d))
                if j >= 41:
                    self.assertGreaterEqual(ways*10**(8*(j-41)),
                                            base*10**j*(10**8+32)**(j-41))

    def test_layout(self):
        for x in self.data["examples"]:
            rows = s.orbit(x, 47)
            self.assertEqual([i for i, y in enumerate(rows) if y == y[::-1]], [47])
        a, b = self.data["examples"][0][:19], self.data["examples"][1][42:61]
        for middle in ([], [b], [b, b], [a, b, a]):
            blocks = [a, *middle, a]
            spaces = [24]*(len(blocks)-1)
            zero = s.layout(blocks, spaces, [False]*len(spaces))
            filled = s.layout(blocks, spaces, [True]*len(spaces))
            original, new = (s.orbit(x, 47) for x in (zero, filled))
            self.assertNotEqual(original[1], new[1])
            self.assertEqual(original[2:], new[2:])
            # Reassign every ordered pair, keeping its sum and a positive lead.
            y = list(filled)
            for i in range(len(y)//2):
                q = int(y[i])+int(y[-1-i])
                y[i], y[-1-i] = str(min(q, 9)), str(max(q-9, 0))
            self.assertEqual(s.orbit("".join(y), 47)[1:], new[1:])
        for blocks, gaps, modes in (([a, a], [23], [True]), ([a, b], [24], [False]),
                                   ([a, a], [22], [True]), ([a, b, a], [24, 24], [False, True])):
            with self.assertRaises(ValueError):
                s.layout(blocks, gaps, modes)

    def test_proof(self):
        z = json.loads(s.PROOF.read_text())
        self.assertEqual(z["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(z["wrong_proof_rejected_by_both"], "Separated.all_widths")
        for path, digest in z["inputs"].items():
            self.assertEqual(sha256((s.ROOT/path).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
