import json
import random
import unittest

from scripts import decimal_ancestry as a


class DecimalAncestry(unittest.TestCase):
    def test_exact_small(self):
        a.controls()
        self.assertEqual([a.maximum(k) for k in range(1, 12)],
                         [1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 4])
        self.assertEqual(a.maximum(20), 34)

    def test_mixed_lengths(self):
        rng = random.Random(2026)
        words = ["99", "88", "10", "1", "2", "1000", "196", "111", "1999", "909"]
        for n in (13, 14, 21, 62, 91, 128, 500, 783, 4000):
            x = str(rng.randrange(1, 10))+"".join(str(rng.randrange(10)) for _ in range(n-1))
            words.extend([x, str(int(x)+int(x[::-1])), a.witness(n, n%2)])
        for w, row in zip(words, a.native(words), strict=True):
            m, b, c, d = a.literal(w)
            self.assertEqual(tuple(map(a.integer, row)), (m, b, c, d))
            self.assertEqual(m, b+c)
            self.assertLessEqual(b, a.maximum(len(w)))
            self.assertLessEqual(b, d)

    def test_zero_and_errors(self):
        for bad in ("0", "012", "9x"):
            with self.assertRaises(ValueError):
                a.native([bad])
        self.assertEqual(a.literal("196"), (7, 0, 7, 0))
        self.assertEqual(a.literal("99"), (1, 1, 0, 9))

    def test_results(self):
        one, ten = json.loads(a.REPORT.read_text())
        self.assertEqual(one["previous_sums"], [[9, 5]])
        self.assertEqual(ten["previous_sums"], [[8, 17]])
        trajectory = json.loads(a.orbit.REPORT.read_text())["trajectories"]
        for row, rec in zip((one, ten), trajectory, strict=True):
            self.assertEqual(row["endpoint_sha256"], rec["integer_sha256"])
            self.assertEqual(row["width"], rec["digits"])
            self.assertEqual(row["step"], rec["steps"])
            self.assertNotEqual(row["parents"]["sha256"], row["roots"]["sha256"])
            self.assertEqual(row["parents"]["first"], row["roots"]["first"])
            self.assertTrue(any(v%2 for v in row["outer_sums"]))
        self.assertEqual([ten[k]["digits"] for k in ("parents", "reached", "roots", "two_steps")],
                         [1369023, 24077, 1369023, 1417850])

    def test_proof(self):
        report = json.loads(a.LEAN.read_text())
        self.assertEqual(report["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(report["wrong_proof_rejected_by_both"], a.KEYS[0])
        self.assertEqual(set(report["inputs"]), {"formal/"+m+".lean" for m in a.MODULES})
        for path, digest in report["inputs"].items():
            self.assertEqual(a.proof_replay.replay.digest(a.ROOT/path), digest)
        self.assertEqual([s.split()[1] for s in report["statements"]
                          if s.startswith("theorem ")], a.KEYS)
