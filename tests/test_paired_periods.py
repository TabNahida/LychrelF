"""Paired strips, including controls against overclaiming exterior returns."""
from copy import deepcopy
from itertools import product
import unittest

from lychrelf import paired
from scripts import verify_paired_periods as audit


class PairedTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = audit.read()
        cls.cases = [(row["base"], hit, c) for row in cls.data["rows"]
                     for hit in row["neutral"] for c in hit["centers"] if c["caps"]]

    def test_all_positive_polynomials(self):
        self.assertEqual(len(self.cases), 26)
        self.assertEqual(sum(audit.verify_example(*item) for item in self.cases), 292)
        for b, hit, center in self.cases:
            for x, a, mid, y in center["example"]["phases"]:
                f, g, h = audit.coefficients(b, x, a, mid, y)
                for k in (0, 1, 5):
                    z = b**k
                    w = ((int(x, b)*z+a*(z-1)//(b-1))*b**len(mid)+int(mid or "0", b))
                    w = (w*z+(b-1-a)*(z-1)//(b-1))*b**len(y)+int(y, b)
                    self.assertEqual((f*z+g)*z+h, w)

    def test_mutated_phase_fails(self):
        b, hit, center = deepcopy(self.cases[0])
        center["example"]["phases"][0][1] = b-1-center["example"]["phases"][0][1]
        with self.assertRaises(ValueError):
            audit.verify_example(b, hit, center)

    def test_scope_and_tightness(self):
        rows = self.data["summary"]
        self.assertEqual(sum(row["schedules"] for row in rows.values()), 14218)
        self.assertEqual(rows["3"]["periods"], [20])
        self.assertEqual(rows["6"]["periods"], [12])
        self.assertEqual((rows["10"]["last_period"], rows["10"]["periods"]), (23, []))
        self.assertEqual(sorted({min(map(int, c["caps"])) for b, _, c in self.cases if b == 6}), [50])
        self.assertEqual(sorted({min(map(int, c["caps"])) for b, _, c in self.cases if b == 3}), [36])

    def test_modes_and_cut_inversion(self):
        for bits in ("00111"*2, "01"*6, "00001110001"):
            for parity in (0, 1):
                modes = paired.modes(bits, parity)
                self.assertEqual(modes.count("L"), modes.count("H"))
                for c in ("0"*len(bits), "1"*len(bits), bits):
                    self.assertEqual(paired.carry_word(10, modes, paired.neutral(10, modes, c)), c)
        for bits in ("1", "", "00", "2", "00111"):
            with self.assertRaises(ValueError):
                paired.modes(bits, 0)

    def test_raw_column_rule(self):
        for b, mode in product((3, 6, 10), "OHL"):
            up, down = (b if mode == "H" else 1), (b if mode == "L" else 1)
            for a, d in product(range(-1, up), range(1-down, 2)):
                for q, choices in paired.local(b, mode, (a, d)).items():
                    for total, (A, D), y, x in choices:
                        self.assertEqual(total, x+y)
                        self.assertEqual(A+up*y, q+b*a)
                        self.assertEqual(b*D+down*x, q+d)
                        self.assertTrue(0 <= x < b and 0 <= y < b)

    def test_duplicate_graph_entries(self):
        for line in ("E 3 4 2 1 4 2", "N 10 00001110001 00111010011 29", "C 7 001001 100100 0 1 1 0"):
            with self.assertRaises(ValueError):
                audit.decode(line+"\n"+line+"\n")
