from hashlib import sha256
import json
import sys
import unittest

from scripts import decimal_signal as s


class DecimalSignalTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if hasattr(sys, "set_int_max_str_digits") and 0 < sys.get_int_max_str_digits() < 5100:
            cls.addClassCleanup(sys.set_int_max_str_digits, sys.get_int_max_str_digits())
            sys.set_int_max_str_digits(5100)

    def test_report(self):
        s.store(s.REPORT, s.evaluate(), False)

    def test_reflected_signs(self):
        # A pulse has odd order exactly K, including its factor of 3.
        a, b = s.observed()
        diff = s.subtract(a["history"], b["history"])
        self.assertEqual(s.gcd(s.score(diff), s.N*s.K), s.N)
        self.assertFalse(any(x == y for x, y in s.residues(diff, 3)))
        self.assertTrue(any(x == y for x, y in s.residues(diff, 8)))

    def test_two_adic(self):
        self.assertEqual(s.tracker(), 328)
        for i, power in ((2, 16), (4, 19), (8, 21), (16, 21)):
            self.assertEqual(s.kernel(i, 3), 2**(3*power))

    def test_class_orders(self):
        report = json.loads(s.REPORT.read_text())["common_input"]
        self.assertEqual(report["pair_orders"], {str(s.K): 32, str(s.K//3): 13})
        rows = report["entries"]
        unknown = [i for i in range(53) if i in s.FREE]
        self.assertEqual(len({tuple(r["history"][i] for i in unknown) for r in rows}), 10)

    def test_invalid_strip(self):
        x, cuts = s.seed(s.BANK, 25, 3, 44)
        j = cuts[0]
        damaged = x[:j]+str((int(x[j])+1) % 10)+x[j+1:]
        with self.assertRaises(ValueError):
            s.trace(damaged, cuts)
        with self.assertRaises(ValueError):
            s.trace(x, cuts, [1, j])

    def test_modulus(self):
        r = s.threshold()
        self.assertEqual(r["least_extra_divisor_mod_2_4_8"], [668614917, 222871639, 222871639])
        for pattern, prime in zip(r["counterexamples"], (222871639, 3*39607)):
            x = s.signed(pattern)
            self.assertTrue(all(abs(t) <= 1 for t in x))
            self.assertTrue(all(d == 1 or x[i]+x[i+1] == 0 for i, d in enumerate(s.D)))
            self.assertEqual(s.gcd(s.K, s.score(x)), prime)

    def test_strips(self):
        data = json.loads(s.REPORT.read_text())["common_input"]["library"]
        self.assertEqual(data["total_per_piece"], 247081091446892509941102280704*10**46)
        y, p = s.seed(s.BANK+s.BANK[:1], 25, 69, 44)
        z = s.splice(y, [0, 2, 0])
        # Changing the high/low split without changing sums preserves T.
        a = list(z)
        for j in range(80, 80+3*222):
            a[j], a[-1-j] = a[-1-j], a[j]
        self.assertNotEqual(z, "".join(a))
        self.assertEqual(s.advance(z), s.advance("".join(a)))
        self.assertEqual(p, [i+76 for i in data["anchors"]])

    def test_six(self):
        x, y = "10009", "101010"
        left, right = [], []
        for _ in range(5):
            left.append(s.records(x)[2])
            right.append(s.records(y)[2])
            x, y = s.advance(x), s.advance(y)
        self.assertEqual(left[1:], right[:-1])
        self.assertEqual(s.possible(left[:1]+right), [])
        self.assertEqual(s.possible(left[1:]), [(0, 0), (1, 16)])

    def test_neutral_projection(self):
        import random
        rand = random.Random(196)
        for _ in range(64):
            u = [rand.randrange(2) for i in s.D]
            v = u[:]
            if rand.randrange(2):
                v[rand.randrange(53)] ^= 1
            tape = [(d, (d*a-1, a), (d*b-1, b)) for d, a, b in zip(s.D, u, v)]
            self.assertEqual(s.project(tape), [(9, 9)] if u == v else [])
            self.assertEqual(s.project(tape), s.possible(tape))

    def test_formal(self):
        data = json.loads(s.LEAN.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(data["wrong_proof_rejected_by_both"], s.KEYS[0])
        self.assertEqual(set(data["inputs"]), {"formal/"+m+".lean" for m in s.MODULES})
        for key in s.KEYS:
            self.assertTrue(any(line.startswith("theorem "+key+" ") for line in data["statements"]),
                            key)
        for path, digest in data["inputs"].items():
            self.assertEqual(sha256((s.ROOT/path).read_bytes()).hexdigest(), digest, path)
