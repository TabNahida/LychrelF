"""Regression tests for the decimal width decoder."""
import json
import unittest

from scripts import decimal_gauge as gauge


class GaugeTests(unittest.TestCase):
    def test_small_and_overlapping(self):
        for x in (1, 9, 10, 11, 19, 91, 99, 101, 109, 909, 999):
            growth, head, units, sums = gauge.orbit(x, 9)
            word = int("".join(map(str, growth)), 2)
            self.assertEqual(gauge.prefix_table()[0][word], sums[0])
            self.assertEqual(sums[0], head[0]+units[0])
        self.assertEqual(gauge.orbit(9)[3][0], 18)
        with self.assertRaises(ValueError):
            gauge.orbit(0)

    def test_all_words(self):
        report = json.loads(gauge.REPORT.read_text())
        rows = [(int(w, 2), *r) for w, *r in report["table"]]
        self.assertEqual(gauge.verify(rows), report)
        self.assertEqual(report["covered_through_width"], [9, 23, 93, 118, 127, 134, 142])
        self.assertEqual(report["ambiguous_eight"]["10100100"], [14, 15])

    def test_sharp(self):
        gauge.sharpness()
        a, b = (gauge.orbit(n) for n in (126, 156))
        self.assertEqual(a[0][:9], b[0][:9])
        self.assertNotEqual(a[0][9], b[0][9])
        self.assertEqual((a[1][1], b[1][1]), (7, 8))

    def test_exports(self):
        data = json.loads(gauge.LEAN.read_text())
        self.assertEqual(data["wrong_proof_rejected_by_both"], gauge.KEYS[0])
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(tuple(line.split()[1] for line in data["statements"]
                               if line.startswith("theorem ")), gauge.KEYS)


if __name__ == "__main__":
    unittest.main()
