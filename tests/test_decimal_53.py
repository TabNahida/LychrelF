"""Check the literal 53-step return, sample all rounds and break the certificates."""
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_53_rounds as d
from scripts.return_seeds import step


def matches(a, b):
    def length(x, y):
        return next((i for i, (r, s) in enumerate(zip(x, y)) if r != s), len(x))

    return (length(a, b), length(a[::-1], b[::-1]),
            length([x+y for x, y in zip(a, a[::-1])],
                   [x+y for x, y in zip(b, b[::-1])]))


class FiftyThree(unittest.TestCase):
    def test_witness(self):
        w = d.example.WITNESS
        seed = w.digits.read_text().strip()
        final, _ = w.record(seed)
        self.assertEqual((len(seed), len(final)), (42615, 42636))
        self.assertEqual(w.source(seed), w.lean.read_text())
        data = json.loads(w.report.read_text())
        self.assertEqual(data["theorems"], w.names)
        for name, h in data["inputs"].items():
            self.assertEqual(sha256((d.ROOT/name).read_bytes()).hexdigest(), h)
        with self.assertRaises(ValueError):
            w.record(seed[:-1]+"9")

    def test_compare_words(self):
        for seed, steps, p in (("196", 513, 17), ("121", 128, 1), ("1221", 74, 80),
                               ("909090992008", 769, 31), ("101010", 53, 53)):
            text = d.db.run("decimal_orbit", seed, steps, "--matches", p)
            rows, tail = text.split("growth ")
            self.assertEqual("growth "+tail, d.guard.orbit.direct(seed, steps))
            expected = []
            a = x = tuple(map(int, seed))
            for i in range(1, steps+1):
                x = step(10, x)
                if i % p == 0:
                    expected.append(matches(a, x))
            self.assertEqual(d.read_matches(rows.splitlines(), steps//p, len(seed)), expected)
        for invalid in ("0", "1x", "-1"):
            with self.assertRaises(ValueError):
                d.db.run("decimal_orbit", 196, 21, "--matches", invalid)

    def test_seed_guard(self):
        k, t, limit = 14, 45, 256
        tape, stats = d.guard.small(k, t, limit)
        with TemporaryDirectory() as tmp:
            path = Path(tmp)
            cuts, source, orbit = (path/name for name in ("cuts", "seed", "orbit"))
            seed = "196"+"0"*(2*k)+"196"
            source.write_text(seed)
            d.db.run("decimal_guard", "--seed", k+3, t, limit, source=source, output=cuts)
            self.assertEqual(cuts.read_bytes(), tape)
            text = d.db.run("decimal_orbit", seed, t, "--cuts", cuts)
            orbit.write_text(text)
            audit = ("audit_decimal_guard", cuts, orbit, k+3, t, limit, "--width", len(seed))
            valid = list(map(int, d.db.run(*audit).split()))
            self.assertEqual(valid[2:], list(stats[2:]))
            with self.assertRaises(ValueError):
                d.db.run(*audit[:-1], len(seed)-1)
            cuts.write_bytes(tape[:-1])
            with self.assertRaises(ValueError):
                d.db.run(*audit)
            with self.assertRaises(ValueError):
                d.db.run("decimal_orbit", seed, t, "--cuts", cuts)

    def test_full_returns(self):
        data = json.loads(d.REPORT.read_text())
        seed = d.example.DIGITS.read_text().strip()
        self.assertEqual(data["digits"], d.db.digest(d.example.DIGITS))
        self.assertEqual([d.split_counts(seed, row["fixed"]) for row in data["splits"]],
                         data["splits"])
        text = d.db.run("decimal_orbit", seed, data["steps"], "--matches", 53)
        rows, tail = text.split("growth ")
        self.assertEqual(d.filehash(rows), data["returns_sha256"])
        self.assertEqual(d.filehash("growth "+tail), data["orbit_sha256"])
        values = d.read_matches(rows.splitlines(), d.ROUNDS, len(seed))
        self.assertEqual(next(i for i, (a, b, _) in enumerate(values) if min(a, b)<10000), 1195)
        self.assertEqual(values[-2:], [(7, 7, 7), (1, 0, 0)])
        samples = {r["round"]: r for r in data["checks"]}
        for k, row in samples.items():
            self.assertEqual([row[c] for c in ("high", "low", "sums")], list(values[k-1]))
            self.assertEqual(row["minimum"], min(min(a, b) for a, b, _ in values[:k]))
        self.assertEqual([samples[k]["guaranteed"] for k in (1000, 1136, 1137, 2000, 2145)],
                         [11348, 10006, 9995, 1436, 18])
        self.assertEqual(data["family"]["steps"], 113736)
        with self.assertRaises(ValueError):
            d.read_matches(["return 1 12 12 11"], 1, len(seed))
        with self.assertRaises(ValueError):
            d.read_depth(d.guard.CUT.pack(2, 0, 1, 0), 3, 1, 2)


if __name__ == "__main__":
    unittest.main()
