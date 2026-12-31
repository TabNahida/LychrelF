"""Long periodic stretches, short marked windows and distance residues."""
from copy import deepcopy
import json
import subprocess
import unittest

from scripts import decimal_periods as sweep


class PeriodTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(sweep.REPORT.read_text())
        cls.plan = json.loads(sweep.PLAN.read_text())

    def test_totals(self):
        report = self.data
        census = report["census"]
        self.assertEqual(report["bound"], 26114)
        self.assertEqual(report["four_pair_bounds"], [218, 203])
        self.assertEqual(census["words"], 750)
        self.assertEqual(census["unmarked"], 316)
        self.assertEqual(census["phases"], 1408)
        self.assertEqual([census["left"], census["right"]], [7985, 9101])
        self.assertEqual(census["by_period"][-1], [53, (2**53-2)//53, 99, 42])
        self.assertEqual(sum(row[1] for row in census["by_period"]), 346703854338999)
        self.assertEqual([w for w, _, n, _ in census["by_period"] if not n],
                         [1, 3, 5, 6, 8, 10, 13, 15])
        self.assertEqual([w for w, _, n, c in census["by_period"] if n and n == c],
                         [2, 12, 19, 21, 22, 23])
        words = sweep.WORDS.read_text()
        sweep.verify_files(report, self.plan, words)
        with self.assertRaises(ValueError):
            sweep.verify_files(report, self.plan, words[words.index("\n")+1:])

    def test_short(self):
        report = self.data["short"]
        plans = sweep.plans(self.plan)
        self.assertEqual(len(plans), 14)
        self.assertEqual((report["runs"], report["tests"]), (8, 125))
        self.assertEqual((report["window"], report["max_columns"]), (355, 31))
        self.assertEqual(report["remaining_words"], [
            "01", "0001", "0000111", "000100011", "001010101", "00001110001",
            "00010010111", "000100100011", "00100101010101"])
        self.assertEqual(max(a+b+len(w) for w, (a, b, _, _) in self.plan["runs"].items()
                             if len(w) <= 13), 163)
        self.assertEqual(max(a+b+len(w) for w, (a, b, _, _) in self.plan["runs"].items()), 492)
        self.assertEqual(sweep.OPEN, {"0001": 2, "000100011": 4, "00001110001": 3})
        for bad in (0, 1, 2):
            plan = deepcopy(self.plan)
            if bad == 0:
                plan["depths"]["0000111"][3] = None
            elif bad == 1:
                plan["cuts"][0][2][0][1] = 120
            else:
                del plan["depths"]["0001"]
            with self.assertRaises(ValueError):
                sweep.plans(plan)

    def test_clock_and_masks(self):
        self.assertTrue(sweep.canonical("0") and sweep.canonical("01"))
        self.assertFalse(sweep.canonical("0101") or sweep.canonical("10"))
        for s in ("bound 20\n10\n", "bound 1\n01\n", "bound 20\n01\n01\n"):
            with self.assertRaises(ValueError):
                sweep.list_words(s, 4)
        with self.assertRaises(ValueError):
            sweep.rows("01 2 0 1 0 0\n", ["01"], 40)
        with self.assertRaises(ValueError):
            sweep.rows("01 2 3 4 0 0\n", ["01"], 40)
        with self.assertRaises(ValueError):
            sweep.stage(["01"], ["01 2 4 0 1 2\n", "01 2 4 1 1 2\n"], 40)
        edges, test = sweep.stage(["0001", "01"],
                                  ["0001 9 8 4 2 8\n01 2 0 0 7 8\n",
                                   "0001 9 8 4 6 5\n01 2 0 0 5 6\n"], 100)
        self.assertEqual(edges, {"0001": (9, 4, 6, 8)})
        self.assertEqual(test["rejection_bound"], 17)
        self.assertEqual(self.data["separation"], dict(word="0001", depth=13, vertices=1803951,
                         phase=2, minimum_gap=24, residues_mod_12=[0], left=479, right=620))

    def test_engines(self):
        if not all((sweep.BIN/name).is_file() for name in sweep.ENGINES):
            self.skipTest("build the two period readers")
        cats = [sweep.list_words(sweep.native(tool, "list", 13), 13) for tool in sweep.ENGINES]
        (l, seq), (r, check) = cats
        self.assertEqual((l, r), (83, 54))
        self.assertEqual(seq, check)
        self.assertEqual(seq, sorted(self.plan["depths"]))
        results = [sweep.native(tool, "check", 17000, 1, stdin="\n".join(seq)+"\n")
                   for tool in sweep.ENGINES]
        kept, _ = sweep.stage(seq, results, 17000)
        self.assertEqual(sorted(kept), sorted(self.data["short"]["remaining_words"][:-1]))
        self.assertEqual(kept["01"][1], 0)
        self.assertEqual(kept["0001"][1], 4)
        # A very small budget cannot rule out a real example.
        for tool in sweep.ENGINES:
            rows = sweep.native(tool, "check", 100, 1, stdin="01\n")
            self.assertGreater(sweep.rows(rows, ["01"], 100)["01"][1], 0)
        for mode in ("windows", "runs"):
            with self.assertRaises(subprocess.CalledProcessError):
                sweep.native(sweep.ENGINES[1], mode, stdin="0 0 0 1 0\n")


if __name__ == "__main__":
    unittest.main()
