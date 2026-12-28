from collections import defaultdict
import json
import subprocess
import unittest

from scripts import decimal_basin as b
from scripts import decimal_branching as t


class DecimalBasin(unittest.TestCase):
    def test_convergence_and_proofs(self):
        data = json.loads(b.REPORT.read_text())
        report = json.loads(b.fixed.REPORT.read_text())
        ex = b.fixed.t.Exterior()
        self.assertEqual(data["merge"], b.merge(ex, report))
        self.assertEqual(data["merge"]["starts"], 481275190)
        self.assertEqual([x["steps"] for x in data["merge"]["by_time"]], [3, 4, 5])
        generated, keys = b.programs(data)
        self.assertEqual(len(keys), 9)
        self.assertEqual(generated, (b.ROOT/"formal/DecimalMergers.lean").read_text())
        branches = json.loads(t.REPORT.read_text())
        self.assertEqual(t.program(branches)[0], (b.ROOT/"formal/DecimalBranchCounts.lean").read_text())
        for stem in ("basin", "branching"):
            replay = json.loads((b.ROOT/f"results/decimal_{stem}_lean.json").read_text())
            self.assertEqual(replay["kernel_replay"], ["leanchecker", "nanoda_bin"])
            for module, digest in replay["inputs"].items():
                self.assertEqual(t.proof_replay.replay.digest(b.ROOT/"formal"/(module+".lean")), digest)

    def test_weights_and_recursion(self):
        target = json.loads(b.REPORT.read_text())
        z = target["merge"]["target"]
        report = json.loads(t.REPORT.read_text())
        for j, row in enumerate(report["classes"]):
            outer = t.outer(z)
            self.assertEqual(outer, {k:row[k] for k in outer})
            for data in row["weights"]:
                self.assertEqual(t.transfer(row["phase"], row["steps"][0], row["body"],
                                            data["weight"]), data)
                vector, matrix = data["initial"], data["matrix"]
                counts = []
                for k in range(33):
                    counts.append(sum(a*c for a, c in zip(vector, data["final"], strict=True)))
                    vector = [sum(vector[i]*w for i, w in r) for r in matrix]
                    if j == 0:
                        if data["weight"] == "pal":
                            self.assertEqual(counts[-1], (22 if k%2 else 18)*2**(k//2)+3)
                        if k >= 3:
                            a, c, d, e = counts[-4:]
                            q, s = data["rate"], data["scale"]
                            self.assertEqual(e+s*q*a, s*d+q*c)
                    else:
                        self.assertEqual(counts[-1], counts[0]*data["scale"]**k)
            z = t.hal.pad(z)
        info = target["ancestors"]
        self.assertEqual([v["steps"] for v in info["layers"] if v["palindromes"]], [6])
        self.assertEqual(info["positive"]-info["strict"], 21)
        self.assertEqual(info["positive"]+info["earlier"], info["count"])
        self.assertEqual(sum(r["count"] for r in info["layers"]), info["count"])
        self.assertEqual(sum(r["through_palindrome"] for r in info["layers"]), info["earlier"])
        self.assertEqual([v["steps"] for v in info["layers"] if v["through_palindrome"]], [7, 8, 9])
        self.assertEqual(info["layers"][6]["through_palindrome"],
                         report["classes"][0]["weights"][1]["terms"][0])
        self.assertEqual(len(info["minimum"]), 158)
        for p in info["words"]:
            self.assertEqual(p, p[::-1])
            seq = t.hal.images(p, 6)
            self.assertEqual(seq[-1], target["merge"]["target"])
            self.assertTrue(all(v != v[::-1] for v in seq[1:]))

    def test_orbit_fields(self):
        start = json.loads(b.REPORT.read_text())["merge"]["target"]
        raw = b.orbit.direct(start, 215)
        result = b.forward(start, raw, 215)
        self.assertEqual(sum(result["mismatches"]), 216)
        for s in (raw.replace("hits", "hits 5"), raw.replace("first ", "first A"),
                  raw.replace("mismatch ", "mismatch 1000 "), raw.replace("last ", "last 0")):
            with self.assertRaises(ValueError):
                b.forward(start, s, 215)

    @unittest.skipUnless((b.db.ENGINE/"decimal_basin").exists(), "build decimal_basin with xmake")
    def test_finite_oracle(self):
        # Every positive ancestor of y is strictly smaller than y.
        limit = 999
        tables = defaultdict(lambda: defaultdict(list))
        for n in range(1, limit):
            y = x = str(n)
            history = ""
            while True:
                z = str(int(y)+int(y[::-1]))
                if int(z) > limit:
                    break
                history = str(len(z)-len(y))+history
                tables[int(z)][history].append(x)
                y = z
        targets = list(range(1, limit+1))
        result = b.solve([tuple(map(int, str(n))) for n in targets])
        for n, entries in zip(targets, result, strict=True):
            self.assertEqual(set(entries), set(tables[n]))
            for history, (info, smallest, palindromes) in entries.items():
                words = tables[n][history]
                self.assertEqual(info["count"], len(words))
                self.assertEqual(info["profiles"], len({(b.fixed.dl.sums(x), x[len(x)//2:len(x)-len(x)//2])
                                                         for x in words}))
                self.assertEqual(b.word(smallest), min(words))
                self.assertEqual(list(map(b.word, palindromes)), sorted(x for x in words if x == x[::-1]))
        for arg in ("0", "0196", "10x"):
            result = subprocess.run([b.db.ENGINE/"decimal_basin"], input=arg.encode(), capture_output=True)
            self.assertNotEqual(result.returncode, 0)

    @unittest.skipUnless((b.db.ENGINE/"decimal_basin").exists(), "build decimal_basin with xmake")
    def test_native_targets(self):
        data = json.loads(b.REPORT.read_text())
        z = data["merge"]["target"]
        self.assertEqual(b.ancestry(z), data["ancestors"])
        self.assertEqual(t.verify(), json.loads(t.REPORT.read_text()))


if __name__ == "__main__":
    unittest.main()
