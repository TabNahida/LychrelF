"""Boundary, completeness, and first-hit checks for the reverse class search."""
import json
import subprocess
import unittest

from scripts import verify_entrance_times as timing
from scripts import verify_short_ancestors as inverse
from scripts.native import executable


class ShortRows(unittest.TestCase):
    def test_mersenne_and_nonprime(self):
        for k in range(2, 61):
            b = 2**k-1
            inverse.check_short(b, inverse.short_rows(b))
            self.assertFalse(inverse.short_rows(b-1))
            self.assertFalse(inverse.short_rows(b+1))
        self.assertEqual(sum(inverse.mass(15, x) for x in inverse.short_rows(15)), 142)

    def test_row_bounds(self):
        for key in ((5, 1, 0, 1), (6, 0, 6, 5), (5, 16, 0, 0), (2, 2, 3, 0)):
            with self.assertRaises(ValueError):
                inverse.split_bounds(7, key)
        self.assertEqual(inverse.mass(7, (6, 7, 6, 5)), 252)
        self.assertEqual(inverse.mass(3, (3, 4, 4, 0)), 1)

    def test_six_odd_endpoints(self):
        for b, row, depth in [(11, (6, 1, 5, 9), 4), (13, (6, 1, 16, 4), 4),
                              (9, (6, 2, 6, 10), 3), (5, (6, 1, 2, 3), 3)]:
            self.assertEqual(inverse.six_rows(b)[row], depth)
        for b in (2, 4, 64, 938, 2**60):
            self.assertEqual(inverse.six_rows(b), {(6, b, b-1, b-2): 1})

    def test_time_profile_and_corrupt_hit(self):
        self.assertEqual(timing.delays(1)["base"], 99)
        self.assertEqual(timing.delays(5)["arrival"], 26)
        self.assertEqual(timing.delays(33)["first"], 68)
        row = (6, 1, 16, 4)
        timing.verify_row(13, row, 4, 2)
        for wrong in (0, 1, 3, 4):
            with self.assertRaises(ValueError):
                timing.verify_row(13, row, 4, wrong)
        with self.assertRaises(ValueError):
            timing.delays(0, {})

    def test_saved_census(self):
        census = json.loads(timing.REPORT.read_bytes())["census"]
        expected = json.loads(inverse.REPORT.read_bytes())["census"]
        self.assertEqual(census["rows_by_width"], expected["class_totals_by_width"])
        self.assertEqual(census["first_by_width"]["5"]["12"], 1)
        self.assertEqual(census["records"][-1]["base"], 516159)

    def test_reject_incomplete_tables(self):
        text = "B 2 2 1\nH 2 6 1 2 1 0\nE 0 0 0 0 0 1\n"
        found, _ = inverse.parse(text, 2, 2, True)
        with self.assertRaises(ValueError):
            inverse.audit(2, found[2])
        for bad in (text.rstrip()[:-1], text+"E\n", text.replace("6 1", "7 1"),
                    text.replace("E ", "H 2 6 1 2 1 0\nE ")):
            with self.assertRaises(ValueError):
                inverse.parse(bad, 2, 2, True)


class InverseNative(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        built = inverse.ROOT/"build/native"
        ctx = executable("short_ancestors", bin_dir=built if (built/"short_ancestors").is_file() else None)
        cls.binary = ctx.__enter__()
        cls.addClassCleanup(ctx.__exit__, None, None, None)

    def query(self, first, last, mode):
        return subprocess.check_output([self.binary], input=f"{first} {last} {mode}\n", text=True)

    def test_inverse_and_timing_modes(self):
        raw, counts = inverse.parse(self.query(2, 35, 1), 2, 35, True)
        for b, found in raw.items():
            old = inverse.audit(b, found)
            data = timing.verify(self.query(b, b, 2), b, b, False)
            self.assertEqual(sum(data["inputs"])+1, old["total"])
        summary = timing.verify(self.query(2, 35, 3), 2, 35, True)
        self.assertEqual(summary["rows_by_width"], counts)
        self.assertEqual(tuple(inverse.census(self.query(2, 35, 0), 35)["bases"]), (3, 7, 15, 31))

    def test_bad_queries_and_64_bit_limit(self):
        for command in ("1 2 1", "2 1 1", "2 4 4", "4 4", f"2 {2**60+1} 3"):
            result = subprocess.run([self.binary], input=command+"\n", capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
        for b in (2**60-1, 2**60):
            timing.verify(self.query(b, b, 2), b, b, False)
