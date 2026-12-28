from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_fixed as f
from scripts import decimal_neutral as neutral


class DecimalFixed(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ex = f.t.Exterior()
        cls.entries, cls.pairs, cls.profile = f.outside(cls.ex)
        cls.report = json.loads(f.REPORT.read_text())

    def test_survivors(self):
        s = self.report
        self.assertEqual(self.profile, s["exterior"])
        self.assertEqual(s["plan"], [list(v) for v in f.PLAN])
        cases = [tuple(map(int, line.split())) for line in f.PROFILES.read_text().splitlines()]
        self.assertEqual(len(cases), s["profiles"])
        self.assertEqual(sha256(f.PROFILES.read_bytes()).hexdigest(), s["sha256"])
        one = [v for v in cases if v[-1] == 1]
        hits = [v for v in cases if v[-1] >= 2]
        self.assertEqual(one, sorted(f.one(self.ex, self.entries)))
        self.assertEqual(f.summarize(self.ex, one, hits, dict(enumerate(s["survival"]))), s["minima"])
        for lo, hi, limit, depth in f.PLAN:
            for m in range(lo, hi+1):
                by_round = s["survival"][m]
                for r in range(limit, f.LIMIT+1):
                    self.assertEqual(by_round[r-2], sum(w == m and k >= r for w, _, _, k in hits))
        self.assertEqual([v["gap"] for v in s["minima"]], [0, 1, 5, 9, 9, 11, 12, 16, 18])
        self.assertEqual([v["shortest"][1]["width"] for v in s["minima"]],
                         [143, 145, 147, 151, 153, 153, 154, 159, 161])
        best = s["minima"][-1]
        self.assertEqual(best["shortest"][0]["width"], 160)
        self.assertEqual(best["shortest"][1]["starts"], 4732740393)
        self.assertEqual(len(best["literal_minimizers"]), 267)

    def test_neutral_exclusions(self):
        basic = json.loads(f.dl.REPORT.read_text())["systems"][-1]["shortest"]
        extra = json.loads(neutral.REPORT.read_text())["minima"][1:]
        gaps = [x["gap"] for x in basic+extra]
        self.assertEqual(gaps, [2, 7, 13, 19])
        self.assertLess(max(map(int, extra[-1]["duration"])), 5*12)
        for row in self.report["minima"]:
            r = row["rounds"]
            cutoff = gaps[r-1] if r <= 4 else 20
            self.assertTrue(all(v["gap"] < cutoff for v in row["by_depth"]))

    def test_distinguish_digits(self):
        x, literal, w = f.replay(self.ex, (18, 51, 46116201153, 9))
        self.assertEqual((literal, w), (1, 11664000))
        self.assertEqual((x[70], x[-71]), ("6", "4"))
        for y in f.t.halves.images(x, 108)[24::12]:
            self.assertEqual(y[:70], x[:70])
            self.assertEqual(y[-70:], x[-70:])
            self.assertEqual((y[70], y[-71]), ("5", "5"))
        for code, width in ((19, 2), (10, 1), (1, 0), (-1, 3)):
            with self.assertRaises(ValueError):
                f.decode(code, width)

    def test_lean_source(self):
        programs, keys = f.programs(self.ex, self.report)
        self.assertEqual(len(keys), 96)
        self.assertEqual(programs["DecimalFixed"], (f.ROOT/"formal/DecimalFixed.lean").read_text())
        replay = json.loads((f.ROOT/"results/decimal_fixed_lean.json").read_text())
        for path, digest in replay["inputs"].items():
            self.assertEqual(f.batch.proof_replay.replay.digest(f.ROOT/path), digest)
        self.assertEqual(replay["kernel_replay"], ["leanchecker", "nanoda_bin"])

    @unittest.skipUnless(all((f.dl.db.ENGINE/x).exists() for x in ("decimal_filter", "decimal_fixed")),
                         "build decimal_filter and decimal_fixed with xmake")
    def test_native_prefix_and_small_inputs(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            src, both = f.inputs(self.entries, self.pairs)
            inp = folder/"cuts"
            inp.write_text(both)
            for k, n, blob in f.filters(self.pairs, 2):
                self.assertEqual(n, [0, 1046, 3022][k])
                self.assertEqual(f.dl.db.run("decimal_filter", k, source=inp), blob)
            file = folder/"out"
            output = subprocess.run([f.dl.db.ENGINE/"decimal_fixed", "0", "3", "2", "0", "none"],
                                    env=dict(os.environ, OMP_NUM_THREADS="2"), input=src,
                                    capture_output=True, text=True, check=True).stdout
            file.write_text(output)
            params = {tag for tag, _, _ in self.entries}, 0, 3, 2, 0, len(self.entries)
            hits, counts = f.collect(file, *params)
            self.assertEqual([counts[i] for i in range(4)], self.report["survival"][:4])
            for h in hits:
                f.replay(self.ex, h)
            for bad in (output[:-1], output+output, output.replace("D 1 ", "D 0 ")):
                file.write_text(bad)
                with self.assertRaises(ValueError):
                    f.collect(file, *params)


if __name__ == "__main__":
    unittest.main()
