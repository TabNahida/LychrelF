import json
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_neutral as n


class Neutral(unittest.TestCase):
    def test_profiles_and_rotation(self):
        data = json.loads(n.REPORT.read_text())
        expected = [(183, 94335495936, 701), (13, 206744, 128), (595, 2309810739, 1513)]
        self.assertEqual([(v["profiles"], v["starts"], v["distinct"]) for v in data["minima"]], expected)
        for row in data["minima"]:
            p, r, m = row["period"], row["rounds"], row["gap"]
            frames = data["frames"][str(p)]
            cases = [(i, tuple(n.dl.ALPHABET.index(c) for c in digits), z)
                     for i, digits, z, _ in row["cases"]]
            self.assertEqual(len(set(cases)), row["profiles"])
            self.assertEqual(n.profile(frames, p, r, m, cases), row)
            for i, q, z in cases:
                d = 123
                x = n.seed(frames[i], d, q, z)
                for j in range(r*p+1):
                    self.assertNotEqual(x, x[::-1])
                    if not j:
                        ends = x[:d], x[-d:]
                    if j%p == 0:
                        self.assertEqual((x[:d], x[-d:]), ends)
                    x = str(int(x)+int(x[::-1]))
        src, keys = n.programs(data)
        self.assertEqual((n.ROOT/"formal/DecimalNeutral.lean").read_text(), src["DecimalNeutral"])
        self.assertEqual(len(keys), 12)
        replay = json.loads((n.ROOT/"results/decimal_neutral_lean.json").read_text())
        self.assertEqual(replay["kernel_replay"], ["leanchecker", "nanoda_bin"])
        for path, digest in replay["inputs"].items():
            self.assertEqual(n.batch.proof_replay.replay.digest(n.ROOT/path), digest)

    def test_reject_corruption(self):
        with TemporaryDirectory() as tmp:
            f = Path(tmp)/"examples"
            ok = "F 0 3 q 5\nD 0 3 1\nD 1 3 0\n"
            f.write_text(ok)
            self.assertEqual(n.read_hits(f, 2, 3), [(0, (16,), "5")])
            for bad in (ok[:-1], ok.replace("q", "z"), ok.replace("5", "10"), ok.replace("D 1", "D 0"),
                        ok.replace("D 0 3 1", "D 0 3 0"), ok.splitlines(True)[0]+ok):
                f.write_text(bad)
                with self.assertRaises(ValueError):
                    n.read_hits(f, 2, 3)

    @unittest.skipUnless(all((n.dl.db.ENGINE/x).exists() for x in n.DIRECTIONS),
                         "build both decimal_neutral executables")
    def test_every_small_center(self):
        with TemporaryDirectory() as tmp:
            file = Path(tmp)/"out"
            prefixes = Path(tmp)/"limits"
            for p in (11, 12):
                for m in (2, 3, 4, 5):
                    limits = {i:[(q,) for q in range(i%4, 19, 5)] for i in range(1, p)}
                    if m >= 4:
                        limits[3] += [(3, 7), (14, 0)]
                    prefixes.write_text("".join(f"{i} "+ "".join(chr(97+x) for x in v)+"\n"
                                               for i, choices in limits.items() for v in choices))
                    hits = []
                    for i in range(p):
                        for q in product(range(19), repeat=m//2):
                            for z in "0123456789" if m%2 else [""]:
                                word = n.dl.sample(q, z)
                                if n.dl.lifetime(p, i, word)[0] >= p:
                                    hits.append((i, q, z))
                    chosen = [(i, q, z) for i, q, z in hits
                              if any(q[:len(v)] == v for v in limits.get(i, []))]
                    for name in n.DIRECTIONS:
                        n.dl.db.run(name, p, 1, m, output=file)
                        self.assertEqual(n.read_hits(file, p, m), hits)
                        n.dl.db.run(name, p, 1, m, "--prefixes", prefixes, output=file)
                        self.assertEqual(n.read_hits(file, p, m), chosen)


if __name__ == "__main__":
    unittest.main()
