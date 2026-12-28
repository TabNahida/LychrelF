import json
import unittest

from scripts import decimal_delay as d
from scripts import proof_replay as pr


class DecimalDelay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalogues = json.loads(d.REPORT.read_text())["catalogues"]
        cls.rows = d.ROWS.read_text().splitlines()

    def test_all_lengths_and_minima(self):
        self.assertEqual([(r["pairs"], r["profiles"], r["maximum"]) for r in self.catalogues],
                         [(1, 18, 2), (2, 342, 8), (3, 6498, 16), (4, 123462, 22)])
        self.assertEqual([len(r["slowest"]) for r in self.catalogues], [8, 4, 7, 10])
        self.assertEqual([r["word"] for r in self.catalogues[2]["slowest"]],
                         ["H82", "H8B", "HH2", "HHB", "HI0", "HI1", "HIA"])
        self.assertEqual(self.catalogues[3]["deepest"], ["H432", "H4C2", "HD32", "HDC2"])
        self.assertEqual(d.verify(d.ROWS.read_text()), {"catalogues": self.catalogues})

    def test_literal_196(self):
        q = d.decode("7I7")
        self.assertEqual(d.verify_row(q, "7I7 6 10 _")["first"], 10)
        self.assertEqual(d.witness(q, "_", 10), ("190796", "17723432771"))
        for x in ("196196", "393494"):
            for j in range(1, 11):
                x = str(int(x)+int(x[::-1]))
                self.assertEqual(x == x[::-1], j == 10)
            self.assertEqual(x, "17723432771")
        self.assertEqual(self.catalogues[3]["samples"]["7I70"]["first"], 14)

    def test_propagating_nines(self):
        for length in (1, 2, 3, 23, 91):
            q = d.decode("A4"+"9"*length)
            self.assertFalse(d.safe(q, 4, free=True))
            self.assertTrue(d.safe(q, 5))
            p, y, lock = d.edges(q)[1]
            self.assertEqual((p, lock), (False, 0))
            self.assertTrue(d.safe(y, 4, lock))
            self.assertFalse(d.safe(y, 3, free=True))
        self.assertEqual(d.witness(d.decode("A49"), "_", 6), ("100949", "16999961"))

    def test_corruptions(self):
        for row in ("7I8 6 10 _", "7I7 7 10 _", "7I7 6 9 _", "7I7 6 11 _",
                    "7I7 6 10 7X", "7I7 0 10 _"):
            with self.subTest(row=row), self.assertRaises(ValueError):
                d.verify_row(d.decode("7I7"), row)

    @unittest.skipUnless((d.db.ENGINE/"decimal_delay").is_file(), "build decimal_delay")
    def test_native_search(self):
        text = "".join(d.db.run("decimal_delay", k) for k in (1, 2, 3))
        self.assertEqual(text.splitlines(), self.rows[:18+342+6498])
        for k in (0, 5, "2x"):
            with self.assertRaises(ValueError):
                d.db.run("decimal_delay", k)

    def test_proof_sources(self):
        for name, body in d.programs(d.ROWS.read_text()).items():
            self.assertEqual((d.ROOT/"formal"/(name+".lean")).read_text(), body)
        info = json.loads((d.ROOT/"results/decimal_delay_lean.json").read_text())
        self.assertEqual(info["wrong_proof_rejected_by_both"], "DecimalDelay.earliest")
        self.assertEqual(info["kernel_replay"], ["leanchecker", "nanoda_bin"])
        for path, digest in info["inputs"].items():
            self.assertEqual(pr.replay.digest(d.ROOT/path), digest)


if __name__ == "__main__":
    unittest.main()
