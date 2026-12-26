"""Check decimal end matches, the sharp threshold, and the maximal-digit replay."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from scripts import decimal_ends as ends, nines


class DecimalGrowthTests(unittest.TestCase):
    def test_agreement_threshold(self):
        data = json.loads((ends.ROOT/"results/decimal_ends.json").read_bytes())
        self.assertEqual(ends.sharp(), data["extremal"])
        self.assertEqual(ends.witnesses(), data["witnesses"])
        self.assertEqual(data["minimum_agreement"], 435)
        self.assertEqual(data["exceptional_steps"], [8, 11, 12, 16, 22, 24, 32, 33])
        self.assertEqual([(r["period"], r["growth"]) for r in data["rows"]], ends.cases_to(33))
        self.assertEqual(sum(r["schedules"] for r in data["rows"]), 285297)
        self.assertEqual({len(bits) for bits in data["cyclic_schedules"]}, set(data["exceptional_steps"]))

    def test_rotations_are_paired(self):
        bits, carry = "00011", "01101"
        key = ends.canonical(bits, carry)
        for j in range(len(bits)):
            b, c = bits[j:]+bits[:j], carry[j:]+carry[:j]
            self.assertEqual(ends.canonical(b, c), key)
            self.assertEqual(ends.canonical(b, "".join(str(1-int(t)) for t in c)), key)
        self.assertNotEqual(key, ends.canonical(bits, carry[1:]+carry[:1]))
        for bad in ("x", "010"):
            with self.assertRaises(ValueError):
                ends.canonical(bits, bad)

    def test_corruption_and_incomplete_coverage(self):
        for bits, data in ends.WITNESSES.items():
            with self.assertRaises(ValueError):
                ends.phases(bits, (*data[:-1], "2"+data[-1][1:]))
        line = "E 2 1 1 2 4 0\n"
        for text in ("", line*2, line.replace(" 4 ", " -1 "), line+"R 021\n"):
            with self.assertRaises(ValueError):
                ends.parse(text, [(2, 1)])

    def test_decimal_digits_in_hex_nibbles(self):
        for digits in ("0", "000", "099", "78006", "90"*64, "100020003", "9"*257):
            d = len(digits)
            x, y = int(digits, 16), int(digits[::-1], 16)
            self.assertEqual(nines.mirror(x, d), y)
            ones = int("1"*d, 16)
            for z in (y, 9*ones-y):
                for c in (0, 1):
                    expected = int(digits)+int(format(z, "x"))+c
                    self.assertEqual(nines.advance(x, z, ones, c), int(str(expected), 16))

    def test_nines_stream(self):
        bonus = 150
        jobs = list(nines.starts(bonus, 2000))
        self.assertEqual(jobs[-1][1]-2*jobs[-1][0], bonus)
        raw = b"".join(map(nines.tail, jobs))
        with tempfile.TemporaryDirectory() as folder:
            expected, other = Path(folder)/"expected", Path(folder)/"native"
            expected.write_bytes(raw)
            for bad in (raw[:-1], raw+b"x", b"\x00"+raw[1:]):
                other.write_bytes(bad)
                with self.assertRaises(ValueError):
                    nines.compare(expected, other, bonus)
            program = nines.ROOT/"build/native/nines"
            if program.is_file():
                for extra in ([], ["--scalar"]):
                    subprocess.run([program, str(bonus), "2000", other, *extra], check=True,
                                   env={**os.environ, "OMP_NUM_THREADS": "2"}, capture_output=True)
                    self.assertEqual(other.read_bytes(), raw)
                    self.assertEqual(nines.compare(expected, other, bonus)["cutoff_digits"], jobs[-1][0])

    def test_ten_thousand_step_margin(self):
        report = json.loads((nines.ROOT/"results/nines.json").read_bytes())
        self.assertEqual(report["cutoff_step"]-2*report["cutoff_digits"], 10_000)
        self.assertEqual(report["finite_widths"], report["cutoff_digits"]-4)
        self.assertEqual(report["explicit_additions"], 120895034)
