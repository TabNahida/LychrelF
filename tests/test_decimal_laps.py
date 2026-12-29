from hashlib import sha256
import json
import subprocess
import unittest

from scripts import decimal_laps as laps


class DecimalLaps(unittest.TestCase):
    def test_full_integer(self):
        for x in [*range(1, 10001), 10**1362+9090900, 10**1750-1]:
            word = str(x).encode()
            self.assertEqual(laps.add(word), str(x+int(word[::-1])).encode())
            self.assertEqual(laps.sums(word, len(word)),
                             bytes(a+b-96 for a, b in zip(word, word[::-1])))

    def test_gates(self):
        for f in (1, 10):
            for a in range(-1, f):
                for c in (0, 1):
                    gate = f, a, c
                    moves = laps.choices(gate)
                    inverse = [0]*19
                    for q in range(19):
                        e, low = divmod(q+c, 10)
                        expect = []
                        for h in range(10):
                            b = q+10*a-f*h
                            if -1 <= b < f:
                                expect.append((low+h, (f, b, e)))
                                inverse[low+h] |= 1 << q
                        self.assertCountEqual(moves[q], expect)
                    self.assertEqual([laps.parents(gate, 1 << y) for y in range(19)], inverse)

    def test_retained_subinterval(self):
        old = [[(0, 0, (f, a, c))] for f, a, c in
               [(1, 0, 0), (10, 0, 1), (1, -1, 0), (1, 0, 0)]]
        paths = [([x], []) for x in range(19)]
        for (_, _, label), in old:
            paths = [(p+[y], gates+[z]) for p, gates in paths
                     for y, z in laps.choices(label)[p[-1]]]
        self.assertTrue(paths)
        middle = laps.lift(old, 1, 3)
        for j in (1, 2):
            self.assertEqual(set(middle[j-1]), {(p[j], p[j+1], g[j]) for p, g in paths})
        for reset in range(19):
            closed = [p for p, _ in paths if p[0] == p[-1] == reset]
            self.assertEqual(bool(closed), laps.lift(old, 0, 4, reset) is not None)
        with self.assertRaises(ValueError):
            laps.lift(old, 1, 5)

    def test_caps_and_counts(self):
        text = laps.TABLE.read_text()
        report = json.loads(laps.REPORT.read_text())
        self.assertEqual(laps.verify(text), report)
        for d, forbidden in zip(laps.DEPTHS, laps.BOUNDS, strict=True):
            entry = report["cases"][str(d)]
            self.assertEqual(entry["excluded"], forbidden)
            self.assertEqual(sum(entry["extra_columns"].values()), 53)
        cases = report["cases"]
        self.assertEqual(cases["50036"]["two"]["22"], dict(profiles=36, starts=2307362040))
        self.assertEqual(cases["55143"]["two"]["24"], dict(profiles=96, starts=7756894500))
        for d, hole in ((50036, 23), (55143, 26)):
            self.assertEqual([laps.width_goal(d, w) for w in (hole-1, hole, hole+1)], [2, 1, 2])
        self.assertEqual(laps.width_goal(50036, 8), 0)

    def test_all_phases(self):
        expected = {21276: (52, 1, 0, 39), 50036: (5, 40, 8, 83), 55143: (0, 3, 50, 86)}
        words = laps.phase_table()
        self.assertEqual(len(words), 102)
        for d, (a, b, c, radius) in expected.items():
            caps = [laps.phase_limit(d, i) for i in range(laps.P)]
            self.assertEqual([caps.count(r) for r in range(3)], [a, b, c])
            self.assertEqual(max(n for (k, _), (_, n) in words.items() if k == d), radius)
        for d, phase in [(50036, 6), (50036, 49), (55143, 45)]:
            x = laps.digits(d).read_bytes().strip()
            for _ in range(phase):
                x = laps.add(x)
            u, n = words[d, phase]
            self.assertEqual(laps.attain(x, d, phase, u), n)
            # Test disjoint copies with an odd, not necessarily symmetric, middle.
            w = x[:d]+u+x[-d:]
            z = w[:d+n]+b"30009"+w[-d-n:]
            if (d, phase) == (50036, 6):
                self.assertEqual(z[d-1:d]+z[-d:-d+1], b"62")
                z = z[:d-1]+b"7"+z[d:-d]+b"1"+z[-d+1:]
            laps.visits(z, d, z[d:-d], laps.phase_limit(d, phase))

    def test_reject(self):
        _, rows = laps.references(21276)
        with self.assertRaises(ValueError):
            laps.proof(rows, 1, [0, 36, 1])
        with self.assertRaises(ValueError):
            laps.proof(rows, 2, [0, 36, 2, 7, 7])
        with self.assertRaises(ValueError):
            laps.verify(laps.TABLE.read_text().replace("B 0 36 1", "B 0 35 1", 1))

    @unittest.skipUnless((laps.decimal_bounds.ENGINE/"decimal_laps").is_file(),
                         "build with xmake")
    def test_native(self):
        f = laps.digits(50036)
        result = laps.decimal_bounds.run("decimal_laps", "census", 50036, 1, 0,
                                         2000000, 8, 4, source=f)
        self.assertIn(result, laps.TABLE.read_text())
        with f.open("rb") as source:
            bad = subprocess.run([laps.decimal_bounds.ENGINE/"decimal_laps", "bound",
                                  "50036", "3", "0", "2"], stdin=source, capture_output=True)
        self.assertNotEqual(bad.returncode, 0)
        self.assertFalse(bad.stdout)

    def test_proof_reports(self):
        for depth in laps.STUDY:
            proof, seed = laps.decimal_full_returns.reconstruct(depth)
            self.assertEqual(proof.lean.read_text(), proof.source(seed))
            report = json.loads(proof.report.read_text())
            self.assertEqual(report["kernel_replay"], ["leanchecker", "nanoda_bin"])
            self.assertEqual(report["theorems"], proof.names)
            for path, digest in report["inputs"].items():
                self.assertEqual(sha256((laps.ROOT/path).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
