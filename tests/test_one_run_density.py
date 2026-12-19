"""Independent finite controls on the residue tests and their proof domains."""
from fractions import Fraction
from itertools import product
import json
from math import gcd
from pathlib import Path
import unittest

from lychrelf.inward_sieve import InwardSieve, scale
from scripts.adjacent_overflows import L, MINIMUM, ZERO, complement, layers, nonnegative, power_family
from scripts import verify_active_prime_density as active
from scripts import verify_multiple_overflow_density as matrix
from scripts import verify_outer_residues as outer
from scripts import verify_two_overflow_density as pair
from scripts import verify_two_sided_density as scalar


def record(stem):
    return json.loads((Path(__file__).resolve().parents[1]/f"results/{stem}.json").read_text())


class ScalarTests(unittest.TestCase):
    def test_ties_and_literal_successors(self):
        self.assertEqual(list(scalar.split(3, 9, 1, 0)), [(3, 1, 0, 0), (2, 1, 3, 0)])
        for p in range(3, 6):
            for n in [10**9, 10**9+1, 10**9+2]:
                self.assertEqual(scalar.inward(p, n, 3, True)[0],
                                 scalar.inward(p, n%((2**(p-1)-1)**3), 3)[0])

    def test_sieve_independence(self):
        for p, J, depth in [(3, 2, 3), (4, 10, 2), (5, 7, 1)]:
            data = scalar.joint(p, J, depth)
            self.assertEqual(data["both"]*data["size"], data["inward"]*data["outward"])
        self.assertGreater(scalar.local_grid(4, 15, 3)["maxima"][-1], 2)

    def test_congruence_on_every_selected_middle(self):
        self.assertEqual(json.loads(json.dumps(outer.scalar())), record("outer_residues")["scalar"])


class MatrixTests(unittest.TestCase):
    def test_domain_and_size_guard(self):
        for gaps in [(), (1,), (1, 1), (1, 0, 3), (1, 3), (2, 1, 1), (2, True), (1, 2.0)]:
            with self.assertRaises(ValueError):
                InwardSieve(gaps)
        sieve = InwardSieve([2, 1])
        for args in [(1, 2), (False, 1), (123, 0), (10**6, 1.0)]:
            with self.assertRaises(ValueError):
                sieve.excludes(*args)
        # n=343 lies exactly on the non-strict side of the error bound.
        self.assertEqual(sieve.counts(343, 1), [1, 0])
        self.assertFalse(sieve.excludes(344, 1))
        self.assertTrue(sieve.excludes(351, 1))
        self.assertFalse(sieve.excludes(352, 1))
        self.assertEqual(matrix.period_five(), record("multiple_overflow_density")["period_five"])

    def test_matrix_and_grid(self):
        for gaps in [(2, 1), (1, 2), (3, 2), (1, 2, 2), (1, 1, 1, 4)]:
            s = InwardSieve(gaps)
            for v in product(range(-1, 2), repeat=s.g):
                self.assertEqual(s.J(s.Q(v)), scale(s.D, v))
                self.assertEqual(s.Q(s.J(v)), scale(s.D, v))
                self.assertEqual(s.divide(s.Q(v)), v)
            self.assertEqual(s.divide(s.ones), None)
            self.assertEqual(len(matrix.full_grid(s, s.W, s.D, 1)), s.D)
            for n in (1, 7, 13):
                self.assertTrue(matrix.raw_replay(s, n+10**12, 1)[1] > 0)
        with self.assertRaises(ValueError):
            list(s.points(s.zeros, 1))

    def test_all_residues_and_isolated_faces(self):
        data = matrix.residue_check((2, 1), 3)
        self.assertEqual(sum(k*v for k, v in data["population"].items()), 343)
        for j in range(3):
            a, b = matrix.face_check((2, 1, 2), 1, j)["classes"]
            self.assertNotEqual(a, b)

    def test_two_layer_extremes(self):
        rows = outer.gaps_check()
        self.assertEqual(len(rows), 70)
        self.assertEqual(sum(bool(r["second"]) for r in rows), 8)
        for r in rows:
            if r["second"]:
                self.assertNotEqual(r["n"]%(2**sum(r["gaps"])-1), 0)
            self.assertTrue(all(2**s*z == r["n"]+r["z"][(i+1)%len(r["z"])]
                                for i, (s, z) in enumerate(zip(r["gaps"], r["z"]))))


class ProjectionTests(unittest.TestCase):
    def test_full_prime_powers(self):
        for den in (1, 3, 5, 7, 15, 21, 35, 105):
            m = 3**3*5**2*7
            d = pair.part(m, den)
            self.assertTrue(m%d == 0 and gcd(d, m//d) == gcd(den, m//d) == 1)
            self.assertEqual(d, (27 if den%3 == 0 else 1)*(25 if den%5 == 0 else 1)
                             *(7 if den%7 == 0 else 1))

    def test_inactive_and_active_projections(self):
        for gaps, factors in [((2, 2), (3, 1)), ((3, 1), (1, 5)), ((4, 2), (7, 9))]:
            s = pair.Pair(gaps)
            self.assertEqual(s.active(s.first), factors)
            self.assertEqual(s.direct(s.first), set(s.real(s.first)))
            self.assertEqual(pair.active_paths(s, 2)["levels"][-1]["paths"],
                             (factors[0]*factors[1])**2)
            self.assertTrue(s.literal(10**9, 2)[0] > 0)
        self.assertEqual(json.loads(json.dumps(pair.circle_faces())),
                         record("two_overflow_density")["circle"])


class ActivePrimeTests(unittest.TestCase):
    def test_schedules_and_simultaneous_wraps(self):
        for gaps in [(1, 1), (2, 1, 1), (2,)]:
            with self.assertRaises(ValueError):
                active.Grid(gaps)
        data = record("active_prime_density")
        self.assertEqual(active.schedule_table(18), data["schedules"])
        self.assertEqual(sum(r["extended"] for r in data["schedules"]), 152)
        self.assertEqual(json.loads(json.dumps(active.face_controls())), data["faces"])

    def test_activation_and_projection(self):
        for g in [(2, 1)*2, (3, 1)*2, (5, 1, 1, 1)]:
            v = active.tower(g, 1, True)
            self.assertTrue(v["active"] > v["initial"])
            self.assertEqual(v["active"]%v["initial"], 0)
            self.assertEqual(v["levels"][0]["retained"], v["active"])
            s = active.Grid(g)
            self.assertEqual(s.Q(s.first), (1,)*len(g))
            self.assertGreater(s.literal(s.D**5+1)[1], 0)

    def test_non_generating_irreducible_examples(self):
        for g, d in [((1, 2, 3, 3), 73), ((2, 5, 4), 89)]:
            s = active.Grid(g)
            self.assertEqual(s.d, d)
            self.assertEqual(sum(z == d for _, _, z in s.real(s.first)), d)
            self.assertEqual(s.solve(s.Q(s.first)), s.first)


class ConsecutiveTests(unittest.TestCase):
    def test_uniform_affine_guards(self):
        self.assertTrue(nonnegative(L-MINIMUM))
        self.assertFalse(nonnegative(-L+MINIMUM-1))
        self.assertTrue(power_family(L/2))
        self.assertFalse(power_family(L/2+1))
        self.assertFalse(power_family(ZERO+Fraction(1, 2)))
        for f, x in [(nonnegative, L-MINIMUM-1), (nonnegative, -L+MINIMUM),
                     (power_family, L+MINIMUM//2), (power_family, L/4)]:
            with self.assertRaises(ArithmeticError):
                f(x)

    def test_all_symbolic_fronts(self):
        saved = record("outer_residues")["consecutive"]
        for t in (1, 2):
            n = t*(L-1)
            for level in layers(t):
                for v in level:
                    self.assertEqual(complement(n, complement(n, v)), v)
            result = outer.adjacent(t, range(3, 9))
            original = saved[t-1]
            original["direct"] = [r for r in original["direct"] if r["ordinary"] <= 8]
            self.assertEqual(json.loads(json.dumps(result)), original)
            self.assertEqual(result["fronts"][-1], 0)


if __name__ == "__main__":
    unittest.main()
