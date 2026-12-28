"""Coverage and regression checks for the eight-step census."""
import json
import subprocess
import unittest

from scripts import eight_returns as eight

ENGINE = eight.ROOT/"build/native/eight_returns"


class EightTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = eight.ROWS.read_text()
        cls.report = json.loads(eight.REPORT.read_text())

    def test_coverage(self):
        self.assertEqual(eight.verify(self.text), self.report)
        self.assertEqual(self.report["counts"], [[4096, 49, 13, 58, 15], [8191, 65, 15, 75, 18]])
        self.assertEqual(self.report["first"]["8"],
                         [8, 20, 114, 126, 242, 426, 802, 834, 1045, 1794, 2313, 2889, 3702, 4501, 5954])
        self.assertEqual(self.report["totals"]["pending"], 0)
        self.assertEqual(sum(r[2] for r in self.report["low"]), 541)
        self.assertEqual(sorted(x for group in eight.batches() for x in group), eight.negatives())

    def test_reject_incomplete_rows(self):
        row = self.text.splitlines()[0].split()[:-2]
        for data in (row[:-1], row[:-1]+["1"], row[:8]+["37"]+row[9:]):
            with self.assertRaises(ValueError):
                eight.parse(" ".join(data), [17])
        a = eight.parse(" ".join(row), [17])
        for field in [1, 7, 10, 11, 13]:
            with self.assertRaises(ValueError):
                eight.combine(a, {17: tuple(x+(i == field) for i, x in enumerate(a[17]))})

    @unittest.skipUnless(ENGINE.is_file(), "build eight_returns for native checks")
    def test_native(self):
        sample = [17, 3217, 4500, 8150]
        rows = []
        for mode in eight.MODES:
            out = eight.batch(ENGINE.parent, None, sample, mode)
            rows.append(eight.parse(out, sample))
            # 8192 is the first case using labels wider than 64 bits.
            wide = eight.batch(ENGINE.parent, None, [8192], mode)
            self.assertEqual(wide.split()[:5], ["8192", "21", "96", "75", "0"])
            for case in ("16", "32768", "114", "17bad"):
                proc = subprocess.run([ENGINE, mode, "100000"], input=case+"\n",
                                      capture_output=True, text=True, timeout=30)
                self.assertNotEqual(proc.returncode, 0, (case, proc.stdout))
        expected = "".join(row for row in self.text.splitlines(True)
                           if int(row.split()[0]) in sample)
        self.assertEqual(eight.combine(*rows), expected)
