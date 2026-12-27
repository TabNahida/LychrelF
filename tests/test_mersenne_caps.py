"""Coverage at arbitrary exponents and local checks on actual digit additions."""
import json
from random import Random
import subprocess
import unittest

from scripts import five_pairs as fp
from scripts import mersenne_caps as mc
from scripts.scale_digits import seed


def accepted(machine, L, sums):
    q, arcs, allowed = machine
    for j in range(L+1):
        bits = sum((x >> j & 1) << i for i, x in enumerate(sums))
        if j == L:
            return bool(allowed[q] >> bits & 1)
        q = arcs[q][bits]


class CapTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.db = mc.read(mc.DATA.read_text())

    def test_mirror_overlap_at_every_depth(self):
        rng = Random(38)
        for b in (3, 7, 31, 63):
            for width in range(1, 14):
                for _ in range(24):
                    x = [rng.randrange(1, b)] + [rng.randrange(b) for _ in range(width-1)]
                    src = [a+c for a, c in zip(x, reversed(x))]
                    z = fp.next_digits(b, x)
                    dest = tuple(a+c for a, c in zip(z, reversed(z)))
                    if len(z) > width:
                        self.assertTrue(mc.can_follow_rise(b, dest[:-1]))
                    for d in range(1, width+1):
                        carry = 0
                        for u in reversed(src[d:]):
                            carry = (u+carry)//b
                        self.assertEqual(fp.columns(b, src[:d], carry),
                                         (dest[:d], len(z) > width))

    def test_legal_columns_survive(self):
        # Generate a real lane, supply its known choices to the bit checker.
        rng = Random(238)
        for L in (5, 6, 7, 11):
            b = 2**L-1
            for d in (0, 1, 2):
                t = L-d
                P = 1 << t
                for x in [0, 1, b-2, b-1, b, 2*b-2]*15 + [rng.randrange(2*b-1) for _ in range(200)]:
                    f, h = rng.randrange(P), rng.randrange(P)
                    I, j, z = rng.randrange(2), rng.randrange(2), rng.randrange(b)
                    a = F = 0
                    u = x
                    for loc in reversed(range(t)):
                        hi, left = divmod(u+(h >> loc & 1), b)
                        lo, right = divmod(u+(f >> loc & 1), b)
                        u = left+right
                        a, F = 2*a+hi, 2*F+lo
                    i, Z = divmod(u+I, b)
                    J, R = divmod(u+j, b)
                    y = z+R
                    delta = x-(a+F+i)*(1 << d)
                    states = [v for v in mc.initial(d, i+2*j) if v[:3] == (I, J, delta)]
                    self.assertEqual(len(states), 1)
                    for loc in range(L):
                        tag = max(0, loc+1-t)
                        p = mc.port(i, j, a >> loc & 1, f >> loc & 1, z >> loc & 1, tag)
                        q = mc.port(I, J, h >> loc & 1, F >> loc & 1, Z >> loc & 1, tag)
                        states = [w for v in states for w, xb, yb, r in mc.extend_symbol(d, v, p)
                                  if (xb, yb, r) == (x >> loc & 1, y >> loc & 1, q)]
                    self.assertEqual([mc.end_bits(d, v, i) for v in states], [(x >> L, y >> L)])
                mc.extend_symbol.cache_clear()

    def test_coverage_and_counting(self):
        report = json.loads(mc.REPORT.read_text())
        self.assertEqual(mc.certificate(self.db), report)
        for row, expected in zip(report["exclusions"], ([0, 42, 26, 26], [17, 0, 0, 0],
                                                         [55, 45, 31, 31])):
            actual = [sum(t["count"] for t in row["classes"]
                          if L == t["start_L"] or (t["unbounded"] and L > t["start_L"]))
                      for L in range(5, 9)]
            self.assertEqual(expected, actual)

    def test_reject_damage(self):
        db = self.db.copy()
        start, arcs, last = db[3, 3, 1]
        db[3, 3, 1] = start, arcs, [0]*len(last)
        with self.assertRaisesRegex(ValueError, "uncovered"):
            mc.verify(db)
        db[8, 5, 1] = 1, [[0]*16, [1]*16], [0, 1]
        with self.assertRaisesRegex(ValueError, "loop"):
            mc.exclusions(db)
        with self.assertRaises(ValueError):
            mc.read(mc.DATA.read_text()+"1\n")

    def test_attaining_suffixes(self):
        for L in (5, 6, 7, 8, 10, 21, 55):
            b = 2**L-1
            x = fp.witness(b) if L < 7 else seed(b, [1, 2])
            n = 9 if L == 5 else 8
            gaps = fp.streak(b, x, n+1)
            self.assertEqual(len(gaps), n)
            for era, steps in enumerate(gaps):
                if era and n-era >= 3:
                    sums = [a+c for a, c in zip(x, reversed(x))]
                    forms = [(0, c) for c in sums[:5]]
                    self.assertFalse(mc.forbidden(forms, L, False))
                    self.assertTrue(mc.after_growth(forms, L, False))
                    for k in range(3, min(n-era, 5)+1):
                        dfa = self.db[n-era, k, sums[0]]
                        self.assertTrue(accepted(dfa, L, sums[1:k]))
                for _ in range(steps):
                    x = fp.next_digits(b, x)

    def test_small_boundaries(self):
        native = mc.ROOT/"build/native"
        if not (native/"five_pairs").is_file():
            self.skipTest("xmake -b five_pairs")
        expected = json.loads(mc.SHORT.read_text())
        for record, case in zip(expected, ((3, 4, 5), (15, 7, 15)), strict=True):
            actual = mc.small_boundary(native, *case)
            self.assertEqual(json.loads(json.dumps(actual)), record)
        self.assertTrue(mc.can_follow_rise(3, [3, 2]))
        self.assertFalse(mc.can_follow_rise(3, [3, 4]))
        self.assertFalse(mc.can_follow_rise(15, [2, 1, 23, 15, 5]))

    def test_native(self):
        binary = mc.ROOT/"build/native/mersenne_caps"
        if not binary.is_file():
            self.skipTest("xmake -b mersenne_caps")
        self.assertEqual(subprocess.check_output([binary]), mc.DATA.read_bytes())


if __name__ == "__main__":
    unittest.main()
