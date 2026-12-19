"""Root multiplicities, halving, arithmetic queries and the two kinds of clearance."""
from fractions import Fraction
import json
import subprocess
import unittest

from scripts import verify_five_chains as chains
from scripts import verify_inverse_interval as interval
from scripts.native import executable


class Formula(unittest.TestCase):
    def test_dyadic_counts(self):
        self.assertEqual(chains.dyadic(2, -1), (7, 23, 53, 45, 43))
        self.assertEqual(chains.dyadic(2, 1), (15, 134, 281, 182, 177))
        self.assertEqual(chains.dyadic(3, 1), (31, 812, 1837, 1206, 1196))
        for bad in ((1, 1), (4, 0), (4, -2)):
            with self.assertRaises(ValueError):
                chains.dyadic(*bad)
        for k in range(2, 33):
            for sign in (-1, 1):
                b = 2**k+sign
                classes, mass, *_ = chains.dyadic(k, sign)
                table = chains.chains(b)
                self.assertEqual(len(table), classes)
                self.assertEqual(sum(chains.inverse.mass(b, key) for key in table), mass)

    def test_scale_separation(self):
        for b in (*range(2, 257), 2**64, 2**64+1, *chains.DELAYED):
            radix = 2*b*b-1
            lower = radix*(b-1)
            roots = {radix*x+b*y+z: t for (x, y, z), t in chains.roots(b)}
            self.assertTrue(all(lower <= a < 2*lower for a in roots))
            for (_, x, y, z), t in chains.chains(b).items():
                code = radix*x+b*y+z//2
                i = max(0, lower.bit_length()-code.bit_length())
                i += int(code << i < lower)
                self.assertEqual(roots[code << i]+i, t)

    def test_clear_coefficients(self):
        least = Fraction(3104, 3401)
        total = Fraction(1, 2)
        self.assertEqual(chains.clear_coefficient(9)/chains.inverse.density(9), least)
        for k in range(2, 50):
            for b in (2**k-1, 2**k+1):
                c = chains.clear_coefficient(b)
                self.assertTrue(least <= c/chains.inverse.density(b) <= 1)
                total += c/2**(k+1)
        self.assertLess(abs(total-Fraction(6845, 5376)), Fraction(1, 2**46))

    def test_counterexample_off_target(self):
        # Two different sums hit the same five-digit class outside E.
        def next_key(x, y, z):
            row = (5, x, y, 2*z)
            bounds = chains.inverse.split_bounds(5, row)
            n = chains.inverse.materialize(5, row, [lo for lo, _ in bounds])
            m = n+chains.arithmetic.number(5, chains.arithmetic.digits(5, n)[::-1])
            a, c, e, f, g = chains.arithmetic.digits(5, m)
            return 5, a+g, c+f, 2*e
        self.assertEqual(next_key(1, 4, 3), (5, 3, 4, 2))
        self.assertEqual(next_key(1, 7, 0), (5, 3, 4, 2))
        self.assertNotIn((5, 3, 4, 2), chains.chains(5))

    def test_report(self):
        result = json.loads(chains.REPORT.read_bytes())
        self.assertEqual(result["carry_bases"], len(chains.SMALL))
        self.assertEqual(result["point_queries"], 1956031)
        self.assertEqual(result["examples"][-1]["base"], 2**521-1)

    def test_interval(self):
        data = json.loads(interval.REPORT.read_bytes())
        self.assertEqual(data["classes"], 23066610)
        self.assertEqual(data["by_first_classes"]["5"]["12"], 1)
        weights = data["by_first_integers"]
        totals = data["including_targets"]
        targets = data["last"]-data["first"]+1
        self.assertEqual(totals["members"], targets+sum(sum(h.values()) for h in weights.values()))
        self.assertEqual(totals["clear_positive"], targets+sum(h["0"] for h in weights.values()))
        self.assertEqual(totals["clear_strict"], targets+sum(data["strict_integers"].values()))
        self.assertEqual(data["positive_minus_strict"], interval.total_gap(20))

    def test_convention_changes(self):
        for n in range(3, 14):
            self.assertEqual(sum(interval.clearance(b)[1] for b in range(2, 2**n+1)),
                             interval.total_gap(n))
        for k in range(2, 65):
            for sign in (-1, 1):
                *_, c, d = chains.dyadic(k, sign)
                self.assertEqual(interval.clearance(2**k+sign), (c, c-d))
        for exponent in (1, 2, 3, 5, 13, 40, 100):
            for odd in (3, 5, 7):
                q = (2**(exponent*odd)+1)//(2**exponent+1)
                b = q*2**(exponent+1)-1
                self.assertEqual(interval.clearance(b)[1], exponent+4)
        self.assertEqual(interval.clearance(10), (921, 1))
        self.assertEqual(interval.clearance(19)[1], 6)
        self.assertEqual(interval.clearance(43)[1], 5)


class Multiprecision(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        built = chains.ROOT/"build/native"
        ctx = executable("five_chains", gmp=True, bin_dir=built if (built/"five_chains").is_file() else None)
        cls.binary = ctx.__enter__()
        cls.addClassCleanup(ctx.__exit__, None, None, None)

    def text(self, spec):
        return subprocess.check_output([self.binary], input=spec+"\n", text=True)

    def test_cases_and_summaries(self):
        for b in (2, 3, 5, 7, 9, 10, 13, 23, 99, 2**63+1, 2**131-1, 10**74):
            full = self.text(f"{b} 1")
            self.assertEqual(full.splitlines()[-5:], self.text(f"{b} 0").splitlines()[-5:])
            table = chains.parse(iter(full.splitlines()), b)
            chains.audit(b, table)
            if b == 10:
                self.assertEqual(chains.stats(b, table, True), (4, 921, 10998, 921, 920))

    def test_lookup(self):
        points = [(10, 196, -1), (10, 0, -1), (10, 1098900, 0), (10, 27972, 3),
                  (4, 255, -1), (4, 318, 2), (3, 13, 6), (2, 22, 2)]
        for b, k in chains.DELAYED.items():
            row = chains.timing.delays(k)
            points.append((b, row["example"], row["arrival"]))
        self.assertEqual(chains.queries(self.binary, points), len(points))

    def test_64_bit_boundary_and_invalid_inputs(self):
        self.assertIn("W 5 64 ", self.text(f"{2**64} 0"))
        for line in ("0 0", "2 1 2", "1 0", "3 3", "10", "5 2 -10", "7 2", "2 2 0 1", "2 0.5"):
            p = subprocess.run([self.binary], input=line+"\n", text=True, capture_output=True)
            self.assertNotEqual(p.returncode, 0, line)

    def test_corruption(self):
        full = self.text("2 1")
        for src in (full.replace(" 2 22", " 2 23", 1), full.replace("E ", "X "),
                    full.replace("H 6", "H 3"), full.replace("B 2", "B 3")):
            with self.assertRaises(ValueError):
                chains.parse(iter(src.splitlines()), 2)
        rows = chains.parse(iter(full.splitlines()), 2)
        with self.assertRaises(ValueError):
            chains.audit(2, rows, {})
        with self.assertRaises(ValueError):
            chains.queries(self.binary, [(3, 13, -1)])

    def test_interval_rejects_wrong_counts_and_times(self):
        table = self.text("2 1").encode()
        old = b"B 2 2 2\nH 2 6 1 2 1 0 0\nH 2 5 2 1 1 2 0\nE 0 0 0 0 1 1\n"
        classes, weights, strict, _ = interval.audit(2, 2, old, table)
        self.assertEqual((sum(classes.values()), sum(weights.values()), sum(strict.values())), (2, 4, 4))
        with self.assertRaises(ValueError):
            interval.audit(2, 2, old, table.replace(b" 2 22", b" 3 22", 1))
        with self.assertRaises(KeyError):
            interval.audit(2, 2, old.replace(b"1 2 0\n", b"1 2 1\n"), table)
