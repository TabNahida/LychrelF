"""Cross-check the three backward constructions by ordinary forward addition."""
import json
from pathlib import Path
import subprocess
import unittest

from scripts import quinary_basin as basin, quinary_span as span, quinary_earlier as early
from scripts.return_seeds import step

BIN = Path(__file__).resolve().parents[1]/"build/native"
APP = BIN/"quinary_entrance"


class QuinaryBasin(unittest.TestCase):
    def test_entrances_and_clocks(self):
        v = early.DIGITS.read_text().strip()
        row, sums = early.verify(v)
        self.assertEqual(row, json.loads(early.REPORT.read_bytes()))
        self.assertEqual(row["first_image"]["sizes"], [118, 123, 183, 225, 147])
        self.assertEqual(sum(q % 2 for q in sums), 349)
        u = span.DIGITS.read_text().strip()
        data = span.verify(u)
        self.assertEqual(data, json.loads(span.REPORT.read_bytes()))
        self.assertEqual(data["failures"], [0, 2, 3, 4, 6])
        for path, value in span.files(u, data).items():
            self.assertEqual(path.read_text(), value)
        x = tuple(map(int, u))
        seen = {}
        for t in range(256):
            self.assertNotEqual(x, x[::-1])
            seen.setdefault(len(x), t)
            x = step(5, x)
        for d, t in seen.items():
            if d < 1594:
                self.assertEqual(t, [0, 3, 5, 7][d-1590])
            else:
                k, r = divmod(d-1594, 10)
                self.assertEqual(t, data["onset"][r]+22*k)
        with self.assertRaises(ValueError):
            span.verify("0"+u[1:])

    def test_ancestor_table(self):
        data = json.loads(basin.REPORT.read_bytes())
        rows = data["branches"]
        self.assertEqual(len(rows), 18)
        self.assertEqual(data["minimum_path"], "100110101001")
        self.assertEqual(set(data["by_width"]), set(map(str, range(1592, 1598))))
        self.assertEqual(data["proper"], sum(r["count"] for r in rows.values()))
        self.assertEqual(data["proper"], sum(data["by_width"].values()))
        self.assertGreater(data["by_width"]["1592"], 574*10**567)
        self.assertEqual(min(r["min_odd"] for r in rows.values()), 14)
        self.assertEqual(max(map(len, rows)), 14)
        for k, row in rows.items():
            self.assertEqual(1598-row["width"], k.count("1"))
            self.assertLessEqual(row["profiles"], row["count"])
            if len(k) > 1:
                self.assertIn(k[:-1], rows)
        x = tuple(map(int, basin.MINIMUM.read_text().strip()))
        self.assertLess(x, tuple(map(int, early.DIGITS.read_text().strip())))
        self.assertEqual(early.advance(x, 12), span.branch(14))

    @unittest.skipUnless(APP.is_file(), "build with xmake")
    def test_every_small_target(self):
        self.assertEqual(basin.tiny(BIN), 3124)
        for target in ("0", "012", "7"):
            p = subprocess.run([APP, "--basin"], input=target.encode(), capture_output=True)
            self.assertNotEqual(p.returncode, 0)
        for data in ("4 0 1", "11 1 1", "13 1 1", "22 0 1"):
            raw = subprocess.check_output([APP, "--history"], input=data.encode())
            x = tuple(map(int, raw.decode().strip()))
            self.assertEqual(step(5, x), tuple(map(int, data.split()[0])))
        for data in ("21 1 1", "10 2 1", "10 1 0", "00 0 1"):
            p = subprocess.run([APP, "--history"], input=data.encode(), capture_output=True)
            self.assertNotEqual(p.returncode, 0)


if __name__ == "__main__":
    unittest.main()
