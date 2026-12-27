"""Check sharp integer streaks and the obstruction-table verifier."""
import itertools
import json
from random import Random
import subprocess
import unittest

from scripts import five_pairs as fp
from scripts.four_pairs import step


class FivePairTests(unittest.TestCase):
    def test_projection_including_the_middle(self):
        rng = Random(415)
        for b in (3, 7, 15, 31, 63, 127):
            for length in range(1, 17):
                for _ in range(45):
                    x = [rng.randrange(1, b)] + [rng.randrange(b) for _ in range(length-1)]
                    depth = (length+1)//2
                    sums = [a+c for a, c in zip(x, reversed(x))]
                    carry = 0
                    for v in reversed(sums[depth:]):
                        carry = (v+carry)//b
                    y = fp.next_digits(b, x)
                    goal = tuple(a+c for a, c in zip(y, reversed(y)))[:depth]
                    actual = fp.columns(b, sums[:depth], carry)
                    self.assertEqual(actual, (goal, len(y) > length))
                    self.assertEqual(actual, step(b, sums[:depth], carry))

    def test_graph_cycles(self):
        fp.shorter_graphs()

    def test_integer_records(self):
        rows = json.loads(fp.REPORT.read_text())
        self.assertEqual([(a["base"], a["pairs"], a["local_maximum"]) for a in rows], fp.CASES)
        for row in rows:
            b = row["base"]
            fp.check_path(b, tuple(row["start"]), row["incoming"])
            if "integer_maximum" in row:
                self.assertEqual(row["gaps"], fp.streak(b, row["digits"], row["integer_maximum"]+1))
                self.assertEqual(len(row["gaps"]), row["integer_maximum"])

    def test_ternary_by_direct_enumeration(self):
        maximum = 0
        for size in range(1, 9):
            for word in itertools.product(range(3), repeat=size):
                if word[0]:
                    maximum = max(maximum, len(fp.streak(3, list(word), 6)))
        self.assertEqual(maximum, 5)

    def test_missing_prefixes(self):
        with self.assertRaisesRegex(ValueError, "uncovered root"):
            fp.verify_table(3, 3, 6, [])
        with self.assertRaisesRegex(ValueError, "uncovered child"):
            fp.verify_table(3, 3, 6, ["1 1 1"])

    def test_growth_after_a_palindrome(self):
        x = [1, 0, 28, 24, 30, 0, 6, 6, 30, 20, 30, 30, 30, 0, 0]
        self.assertEqual(fp.streak(31, x, 8), [6]+[5]*7)
        for _ in range(10):
            self.assertNotEqual(x, x[::-1])
            x = fp.next_digits(31, x)
        self.assertEqual(x, x[::-1])

    def test_seven(self):
        for m in (2, 5, 41, 120):
            word = "43042403"+"35253632"+"6"*m+"23624263"+"31413034"
            x = fp.next_digits(7, list(map(int, word)))
            self.assertEqual(fp.streak(7, x, m-1), [3]*(m-1))

    def test_native_small(self):
        binary = fp.ROOT/"build/native/five_pairs"
        if not binary.is_file():
            self.skipTest("xmake -b five_pairs")
        a = fp.certify(binary.parent, 3, 4, 5)
        self.assertEqual(a["integer_maximum"], 5)
        for args in (["4", "3", "8"], ["2047", "7", "8"], ["3", "3", "7"]):
            self.assertNotEqual(subprocess.run([binary, *args], capture_output=True).returncode, 0)


if __name__ == "__main__":
    unittest.main()
