"""All-width obstructions, examples and kernel exports for short periods."""
import json
import subprocess
import unittest

from scripts import decimal_short_period as period


class DurationTests(unittest.TestCase):
    def test_examples(self):
        data = json.loads(period.REPORT.read_text())
        self.assertEqual(data["threshold"], 41)
        self.assertEqual(data["remaining_periods_through_ten"], [2, 4, 7, 9])
        expected = {1: 4, 3: 13, 5: 40, 6: 19, 8: 19, 10: 38}
        self.assertEqual({r["period"]: r["maximum"] for r in data["bounds"]}, expected)
        for row in data["bounds"]:
            x, w, m = row["start"], row["block"], row["maximum"]
            trace = ""
            for _ in range(m+1):
                y = x + int(str(x)[::-1])
                trace += "1" if y >= 10**len(str(x)) else "0"
                x = y
            self.assertEqual(trace[:m], (w*m)[:m])
            self.assertEqual(period.least(trace[:-1]), row["period"])
            self.assertGreater(period.least(trace), row["period"])

    def test_locks(self):
        self.assertEqual(period.transition([11, 0, 9], 1)[2], 1)
        self.assertEqual(period.transition([11, 9], 0)[2], 2)
        self.assertEqual(period.transition([11, 9], 1)[2], 3)
        self.assertEqual(period.transition([1, 9], 1)[2], 3)
        self.assertEqual(period.transition([11, 0, 8], 1)[2], 3)

    def test_certificates(self):
        data = json.loads(period.REPORT.read_text())
        self.assertEqual(sum(r["nodes"] for r in data["factors"]), 5792)
        self.assertEqual(sum(r["roots"] for r in data["factors"]), 1307)
        if not period.ENGINE.is_file():
            self.skipTest("build decimal_pulse for proof reconstruction")
        lines = period.request(period.ENGINE)
        self.assertEqual(period.verify(lines), data)
        for bad in (lines[:-1], lines[1:], lines+["r 0"],
                    [lines[0], lines[1].replace("-1", "0", 1), *lines[2:]]):
            with self.assertRaises(ValueError):
                period.bans(bad)
        for job in ("00 0", "000 19", "0", "02 11"):
            proc = subprocess.run([str(period.ENGINE), "--short"], input=job, text=True,
                                  capture_output=True)
            self.assertNotEqual(proc.returncode, 0)

    def test_exports(self):
        data = json.loads(period.LEAN.read_text())
        self.assertEqual(data["wrong_proof_rejected_by_both"], period.KEYS[0])
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(tuple(row.split()[1] for row in data["statements"]
                               if row.startswith("theorem ")), period.KEYS)


if __name__ == "__main__":
    unittest.main()
