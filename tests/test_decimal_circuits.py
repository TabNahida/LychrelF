"""The three temporal projections and the decimal growing-word exclusion."""
from copy import deepcopy
import json
import subprocess
import unittest

from scripts import decimal_circuits as dc

BIN = dc.ROOT / "build/native"


class DecimalCircuitTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(dc.REPORT.read_text())

    def test_table(self):
        r = self.report
        self.assertEqual(r["through"], 47)
        self.assertEqual(len(r["scan"]), 12)
        self.assertEqual(dc.check_rows(r["scan"]),
                         {"projections": r["projections"], "walks": r["walks"]})
        self.assertEqual(max(v["discard"] for v in r["projections"].values()), 17716)
        self.assertEqual([sum(z[mode]["visits"] for z in r["scan"])
                          for mode in ("direct", "inverse")], [8344224008, 22155522747])
        for s, periods in ((dc.EIGHT, [20, 48, 61, 64, 69, 92, 97]),
                           (dc.ELEVEN, [1]), (dc.TWELVE, [1, 9])):
            w = r["walks"][s]
            self.assertEqual([a["period"] for a in w], periods)
            for k, a in zip(periods, w):
                self.assertEqual(a["widths"], [[k, k]])
                self.assertEqual(a["neutral"], k == 1)

    def test_bound(self):
        self.assertEqual([dc.bound(k) for k in (9, 16, 20)], [20, 63, 99])
        self.assertEqual(dc.short(dc.TWELVE*3), dc.TWELVE)
        self.assertEqual(dc.short(dc.EIGHT*5), dc.EIGHT)
        self.assertEqual(dc.short(dc.ELEVEN*4), dc.ELEVEN)
        r = deepcopy(self.report["scan"])
        r[-1]["direct"]["live"] += 1
        with self.assertRaises(ValueError):
            dc.check_rows(r)

    def test_separators(self):
        table = self.report["seams"]
        self.assertEqual(list(dc.openings()), [(r["pattern"], r["carries"]) for r in table])
        self.assertEqual(sum(sum(r["levels"]) for r in table), 2948697)
        self.assertEqual(max(len(r["levels"]) for r in table), 8)
        for r in table:
            if r["pattern"].count("L") < 3:
                self.assertEqual(dc.seam(r["pattern"], r["carries"]), r["levels"])

    def test_native(self):
        for name in ("decimal_circuits", "audit_decimal_circuits", "decimal_seams"):
            if not (BIN/name).exists():
                self.skipTest("build decimal circuit programs with xmake")
        for name, mode in (("decimal_circuits", "direct"), ("audit_decimal_circuits", "inverse")):
            cases = [r for r in self.report["scan"] if len(r["schedule"]) <= 12]
            for case in cases:
                s = case["schedule"]
                run = subprocess.run([BIN/name], input=s+"\n", text=True, check=True,
                                     capture_output=True)
                self.assertEqual(dc.parse(run.stdout, s, mode == "direct"), case[mode])
                bad = run.stdout.splitlines()
                bad.pop(next(i for i, line in enumerate(bad) if line.startswith("V ")))
                with self.assertRaises(ValueError):
                    dc.parse("\n".join(bad), s, mode == "direct")
        req = "".join(p+" "+c+"\n" for p, c in dc.openings())
        rows = subprocess.check_output([BIN/"decimal_seams"], input=req, text=True)
        self.assertEqual([list(map(int, line.split()[2:])) for line in rows.splitlines()],
                         [item["levels"] for item in self.report["seams"]])


if __name__ == "__main__":
    unittest.main()
