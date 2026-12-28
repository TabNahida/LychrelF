import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_terminal as t


class Terminal(unittest.TestCase):
    def test_boundaries(self):
        report = json.loads(t.REPORT.read_text())
        self.assertEqual(report["neutral"], t.dl.db.digest(t.dn.REPORT))
        self.assertEqual(report["signature"], list(t.dl.SIGNATURE))
        tables = json.loads(t.dn.REPORT.read_text())["minima"]
        cases = {z["period"]:z for z in tables if z["rounds"] == 4}
        self.assertEqual([a["period"] for a in report["systems"]], [11, 12])
        for p, stats in zip((11, 12), report["systems"], strict=True):
            z = cases[p]
            self.assertEqual(stats["gap"], z["gap"])
            self.assertEqual(stats["minimum_profiles"], len(z["cases"]))
            self.assertEqual(stats["gap"]-4*stats["fee"], stats["constant"])
            self.assertGreaterEqual(stats["gap"], 2*stats["max_pairs"])
            self.assertEqual(sum(stats["excess"].values()), stats["leaves"])
            self.assertEqual(sum(stats["positive_at_minimum"].values()), z["profiles"])
            self.assertLessEqual(max(map(int, stats["positive_at_minimum"])), 0)
        a, b = report["systems"]
        self.assertEqual((a["constant"], b["constant"]), (9, 15))
        self.assertTrue(a["equality_only_four"])
        self.assertNotIn("0", a["positive_at_minimum"])
        self.assertEqual(a["weighted"]["bonus"], 11)
        self.assertEqual((a["extra"], a["equality_tested"]), (14230, 5380))
        self.assertEqual(sum(a["remaining"].values()) + a["extra"],
                         sum(a["weighted"]["remaining"].values()))
        self.assertEqual(sum(b["remaining"].values()), 61695)
        self.assertEqual(t.deviation(cases[11]), [0, 0, 0, 29, 154])
        self.assertEqual(a["final_deviations"], t.deviation(cases[11]))

    def test_charges_by_direct_addition(self):
        # Use the full words and rediscover the moving neutral boundary.
        data = json.loads(t.dn.REPORT.read_text())
        z = data["minima"][0]
        self.assertEqual((z["period"], z["rounds"]), (11, 4))
        ds = [0]*5
        for phase, word, center, _ in z["cases"]:
            q = [t.dl.ALPHABET.index(c) for c in word]
            x = t.dn.seed(data["frames"]["11"][phase], 58, q, center)
            deviations = 0
            for j in range(44):
                if (j+phase)%11 == 0:
                    a = [int(x[k])+int(x[-1-k]) for k in range(58, len(x)//2)]
                    while a and a[0] == 9:
                        a.pop(0)
                    deviations += tuple(a[:8]) != t.dl.SIGNATURE
                x = str(int(x)+int(x[::-1]))
            ds[deviations] += 1
        self.assertEqual(ds, t.deviation(z))

    def test_bad_certificate(self):
        with TemporaryDirectory() as tmp:
            f = Path(tmp)/"incoming"
            rows = [{():(), **{(x,):() for x in range(10, 19)}} for _ in range(11)]
            bad = [f"{i} {c} "+"0 "*11+"\n" for i in range(11) for c in t.dl.ALPHABET[10:]]
            for lines in (bad, bad*2, ["0 A -1 "+"0 "*10+"\n"]+bad[1:]):
                f.write_text("".join(lines))
                with self.assertRaises(ValueError):
                    t.incoming(f, 11, rows, 25)

    def test_lean(self):
        data = json.loads((t.ROOT/"results/decimal_terminal_lean.json").read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(data["sha256"],
                         t.dn.batch.proof_replay.replay.digest(t.ROOT/"formal/DecimalTerminal.lean"))
        self.assertEqual(data["wrong_proof_rejected_by_both"], "DecimalTerminal.terminal")


if __name__ == "__main__":
    unittest.main()
