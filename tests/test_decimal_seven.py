import json
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_seven as seven

c = seven.c


class SevenGaps(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(seven.REPORT.read_text())
        cls.ex = c.track.Exterior()

    def test_counts_and_replay(self):
        data, text = seven.replay(self.ex)
        self.assertEqual(data, self.data)
        self.assertEqual(text, seven.PROFILES.read_text())
        self.assertEqual(data["trials"], {"28": 5940574255043, "29": 41729026068917})
        row, = data["minima"]
        self.assertEqual((row["rounds"], row["cap"]), (7, 29))
        self.assertEqual((row["sums"]["profiles"], row["digits"]["profiles"]), (419, 419))
        self.assertEqual([(v["width"], v["stride"], v["profiles"], v["integers"])
                          for v in row["digits"]["widths"]],
                         [(161, 0, 17, 27964452), (167, 0, 210, 203107974342),
                          (173, 6, 419, 6912068093241)])
        for mode in ("digits", "sums"):
            for v in row[mode]["widths"]:
                for i in range(5 if v["stride"] and mode == "digits" else 1):
                    seed = c.extend(v["least"], i)
                    self.assertEqual(c.verify_example(seed, 7, 29, mode == "digits"),
                                     [d+3*i for d in v["depths"]])

    def test_missing_and_altered_partition(self):
        groups = deepcopy(self.data["minima"][0]["census"])
        with self.assertRaises(ValueError):
            seven.summarize(self.ex, [], groups[:-1])
        groups[0]["runs"][0]["trials"] += 1
        with self.assertRaisesRegex(ValueError, "trial count"):
            seven.summarize(self.ex, [], groups)

    def test_phase_partitions(self):
        _, table = c.neutral_graph()
        original = table.splitlines()
        for i in range(12):
            rows = seven.neutral_phase(table, i).splitlines()
            self.assertEqual(rows[0], "24")
            for j in range(12):
                a = 1+3*j
                self.assertEqual(rows[a], original[a])
                self.assertEqual(rows[a+1:a+3], original[a+1:a+3] if i == j else ["0", "0"])
            self.assertEqual(rows[37:], original[37:])
        for i in (-1, 12):
            with self.assertRaises(ValueError):
                seven.neutral_phase(table, i)
        with self.assertRaises(ValueError):
            seven.neutral_phase(table+"0\n", 0)

    @unittest.skipUnless(all((c.dl.db.ENGINE/x).is_file() for x in
                             ("decimal_tracking", "audit_decimal_caps")), "build with xmake")
    def test_prefix_partition_union(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            original = folder/"full"
            original.write_text(c.neutral_graph()[1])
            for parity in range(2):
                opts = (4, parity, 3)
                path = folder/"prefixes"

                def collect(graph):
                    c.dl.db.run("decimal_tracking", "prefixes", *opts, source=graph, output=path)
                    c.dl.db.run("audit_decimal_caps", *opts, path, source=graph)
                    return path.read_bytes()

                parts = []
                for i in range(12):
                    file = folder/str(i)
                    file.write_text(seven.neutral_phase(original.read_text(), i))
                    parts.append(collect(file))
                self.assertEqual(collect(original), b"".join(parts))

    def test_proof(self):
        programs, keys = c.programs(self.data, seven=True)
        self.assertEqual(len(keys), 3)
        self.assertEqual(programs["DecimalSeven"], (c.ROOT/"formal/DecimalSeven.lean").read_text())
        report = json.loads((c.ROOT/"results/decimal_seven_lean.json").read_text())
        self.assertEqual(report["wrong_proof_rejected_by_both"], keys[0])
        self.assertEqual(report["kernel_replay"], ["leanchecker", "nanoda_bin"])
        for path, sha in report["inputs"].items():
            self.assertEqual(c.fixed.batch.proof_replay.replay.digest(c.ROOT/path), sha)


if __name__ == "__main__":
    unittest.main()
