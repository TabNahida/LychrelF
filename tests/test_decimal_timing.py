from hashlib import sha256
import json
import unittest

from scripts import decimal_timing as clock


class DecimalTiming(unittest.TestCase):
    def test_same_cut_and_different_phases(self):
        a, b = clock.examples()
        self.assertEqual((a["phase"], b["phase"]), (10, 27))
        self.assertEqual((a["cut"], b["cut"]), (54, 54))
        self.assertEqual(a["readings"][:-1], b["readings"][:-1])
        self.assertNotEqual(a["readings"][-1], b["readings"][-1])
        self.assertEqual(len(b["growth"]), 68)
        with self.assertRaises(ValueError):
            clock.integer(b["phase"], a["initial"])

    def test_reconstruct_the_middle(self):
        ref = (clock.ROOT/"results/decimal_55143.txt").read_text().strip()
        for (phase, seed), (d, r, ell, q) in zip(
                clock.INTEGERS, [(10, 3, 33, [6, 2, 13, 0, 3, 10, 13, 12]),
                                 (16, 2, 27, [6, 4, 13, 2, 2, 11, 18, 3, 10])], strict=True):
            x = ref[:500]+ref[-500:]
            for _ in range(47+phase):
                x = str(int(x)+int(x[::-1]))
            v = [18]*r+[18-u for u in reversed(q)]+[9]*ell+q+[0]*r
            a = "".join(str(min(9, u)) for u in v)
            b = "".join(str(max(0, u-9)) for u in reversed(v))
            self.assertEqual(x[:d]+a+b+x[-d:], seed)
            self.assertEqual(d+r+len(q)+ell, clock.CUT)

    def test_local_witnesses(self):
        closed, *finite = clock.local_pairs()
        self.assertEqual([r["length"] for r in finite], [80, 73, 72, 68])
        for row in closed["paths"]:
            self.assertEqual(row["initial"], row["final"])
        w = closed["common_readings"]
        self.assertTrue(all(a != b for a, b in zip(w, w[53:])))
        self.assertEqual(set(w[:53]), set("01"))
        self.assertEqual(clock.enumeration(2), ([[23]], {}))
        self.assertEqual(len(clock.enumeration(3)[1][107]), 6)

    def test_seventeenth_column(self):
        lines = clock.CERTIFICATE.read_text().splitlines()
        hard = [s.split() for s in lines if s.startswith("stop") and s.split()[5] == "17"]
        self.assertEqual(len(hard), 4)
        for _, a, b, bits, side, k, *positions in hard:
            windows = list(map(int, positions))
            self.assertEqual((a, b, side), ("21", "38", "0"))
            clock.exclude(int(a), bits, int(k), windows)
            with self.assertRaises(ValueError):
                clock.exclude(int(a), bits, 16, windows[:-2])
        with self.assertRaises(ValueError):
            clock.exclude(int(a), bits, 17, windows[:-1]+[1000])

    def test_certificate(self):
        data = json.loads(clock.REPORT.read_text())
        self.assertEqual(data["certificate_sha256"], sha256(clock.CERTIFICATE.read_bytes()).hexdigest())
        self.assertEqual(data["integers"], clock.examples())
        self.assertEqual(data["witnesses"], clock.local_pairs())
        hist = data["exclusions_by_readings_and_first_failed_column"]
        for n, k in clock.THRESHOLDS.items():
            self.assertEqual(max(map(int, hist[str(n)])), k)
        self.assertEqual([sum(row.values()) for row in hist.values()], [214, 169, 45, 30])

    def test_lean(self):
        data = json.loads(clock.LEAN.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertIn(data["wrong_proof_rejected_by_both"], clock.KEYS)
        for key in clock.KEYS:
            self.assertTrue(any(s.startswith("theorem "+key+" ") for s in data["statements"]))
        self.assertEqual(set(data["inputs"]), {"formal/"+m+".lean" for m in clock.MODULES})
        for path, digest in data["inputs"].items():
            self.assertEqual(sha256((clock.ROOT/path).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
