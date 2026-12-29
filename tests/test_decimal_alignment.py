import hashlib
import json
import subprocess
import unittest

from scripts import decimal_alignment as a


class DecimalAlignment(unittest.TestCase):
    def test_one_group(self):
        self.assertEqual(len(a.RUNS), 32)
        self.assertEqual(sum(a.RUNS), 21)
        self.assertEqual("".join("1"*n+"0" for n in a.RUNS), a.co.GROWTH)
        for q in set(range(19))-{9}:
            for gains in set(a.RUNS):
                for d, (y, gates) in a.options(q, gains).items():
                    self.assertEqual(len(gates), gains+1)
                    w = (q+10*gains) % 20
                    self.assertEqual(y, (2*w+1+d) % 21)
                    self.assertEqual(a.co.signed(gates[-1]), (1, -d, w//10))

    def test_bit_sets(self):
        for g in range(26):
            for mask in (1, 9, 1 << 360, (1 << 361)-1, 0xFFFF00AB << 11):
                result = 0
                for j in range(361):
                    if mask >> j & 1:
                        for x, h in a.co.MOVES[g][j//19]:
                            for y, _ in a.co.MOVES[h][j % 19]:
                                result |= 1 << (19*x+y)
                self.assertEqual(a.forward(mask, g), result)

    def test_margins(self):
        whole = a.coarse(7, 5, 0, 5)
        self.assertTrue(whole)
        self.assertEqual({a.complement(x, w) for x, w in whole}, whole)
        middle = {(19*a.skip(x//19, w[:2], 0)+a.skip(x % 19, w[:2], 7), w[2:4])
                  for x, w in whole}
        self.assertEqual(middle, a.coarse(7, 5, 2, 4))
        with self.assertRaises(ValueError):
            a.coarse(17, 1, 0, 1)

    def test_lifts(self):
        for q in (0, 3, 12, 17):
            for w in ("00", "01", "10", "11"):
                try:
                    graph = a.segment(q, w, 16)[1]
                except KeyError:
                    continue
                for k in (3, 4):
                    exact = graph
                    for _ in range(k-1):
                        if exact:
                            exact = a.laps.lift(exact, 0, len(exact))
                    self.assertEqual(a.supports(graph, k), bool(exact))

    def test_cycles(self):
        rows = a.witnesses()
        self.assertEqual([p["period"] for p in rows], [80, 160, 160, 64, 64, 64, 64])
        for r, size in ((7, 2), (12, 2), (16, 10)):
            z = a.sample_windows(r, 128)
            self.assertEqual(len(z), size)
            self.assertEqual(a.core(z, r), (z, 0))
            self.assertEqual(a.extend(z, r), a.sample_windows(r, 160))
            a.classify(z, r, 7)
            with self.assertRaises(ValueError):
                a.classify(z, r, 9)
            self.assertFalse(a.core({next(iter(z))}, r)[0])
        with self.assertRaises(ValueError):
            a.cycle((2, a.SAMPLES[3][1], 0))

    def test_report(self):
        data = json.loads(a.REPORT.read_text())
        self.assertEqual(data, a.report(data["cases"]))
        self.assertEqual(data["windows"], {"7": 736, "8": 736, "9": 736})
        for k, total in ((7, 288), (8, 64), (9, 0)):
            self.assertEqual(total, sum((16 if p["offset"] == 16 else 32) *
                                        p["overlaps"].get(str(k), 0)
                                        for p in data["cases"]))
        for case in data["cases"]:
            at = a.LEFT
            for step in case["stages"]:
                at += 32*step["rounds"]
                self.assertEqual(step["margin"], at)
                self.assertEqual(step["window"], step["bits"]+2*at)
                self.assertLessEqual(step["retained"], step["supported"])
                self.assertLessEqual(step["supported"], step["tested"])
            self.assertEqual(case["stages"][-1]["retained"], 0)

    def test_lean(self):
        report = json.loads(a.LEAN.read_text())
        self.assertEqual(report["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertIn(report["wrong_proof_rejected_by_both"], a.KEYS)
        self.assertEqual(set(report["inputs"]), {"formal/"+m+".lean" for m in a.MODULES})
        for path, digest in report["inputs"].items():
            self.assertEqual(hashlib.sha256((a.ROOT/path).read_bytes()).hexdigest(), digest)

    @unittest.skipUnless(a.ENGINE.is_file(), "build with xmake")
    def test_arguments(self):
        for flag in ("0", "-1", "17", "16xyz"):
            p = subprocess.run([a.ENGINE, flag], capture_output=True)
            self.assertNotEqual(p.returncode, 0)
            self.assertFalse(p.stdout)


if __name__ == "__main__":
    unittest.main()
