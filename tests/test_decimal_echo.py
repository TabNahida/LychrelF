"""Check the finite decimal copying and spatial-period consequences."""
import json
import unittest

from scripts import decimal_echo as echo, decimal_spatial as spatial


class EchoTests(unittest.TestCase):
    def test_both_parities(self):
        for x in (1, 9, 10, 99, 100, 196, 10000, 10989):
            for t in range(24):
                for extra in (0, 1):
                    row = echo.run(x, t, extra)
                    self.assertEqual(row["width"], 2*len(str(x))+2*((3*t+10)//5)
                                     +(3*t+10)//4+1+extra)
                    self.assertEqual(row["band_visits"], [])
                    self.assertEqual(len(row["growth"]), t)
        for args in ((0, 1), (10, -1), (11, 2, -1)):
            with self.assertRaises(ValueError):
                echo.lift(*args)

    def test_witnesses(self):
        for row in json.loads(echo.REPORT.read_text()):
            self.assertEqual(echo.run(row["reference"], row["additions"], row["extra_digits"]), row)
        self.assertEqual(echo.lift(1, 4), (1000000000000001, 1000099999800001))

    def test_period(self):
        for w in (b"a", b"ab", b"a"*11, b"aba"*9, b"1234321234321234", b"abcdeedcba",
                  b"abcdedcbaabcdedcba", b"abcdefghij" * 3 + b"abc"):
            expected = next(i for i in range(1, len(w)+1) if w[i:] == w[:-i])
            self.assertEqual(spatial.least(w), expected)
        data = json.loads(spatial.REPORT.read_text())
        self.assertEqual(spatial.examples(), data["examples"])
        for x, y, i in data["first_mismatches"]:
            self.assertEqual(spatial.first_mismatch(x, y), i)

    def test_lean(self):
        for module in (echo, spatial):
            data = json.loads(module.LEAN.read_text())
            self.assertEqual(data["wrong_proof_rejected_by_both"], module.KEYS[0])
            self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
            self.assertEqual(tuple(line.split()[1] for line in data["statements"]
                                   if line.startswith("theorem ")), module.KEYS)


if __name__ == "__main__":
    unittest.main()
