"""Independent small Boolean oracles and carry-layout certificate checks."""

from itertools import product
import json
from pathlib import Path
import random
import unittest

from lychrelf.carry_search import _boolean_search, prepare_carry_layout, solve_carry_layout
from lychrelf.certificates import verify_affine_family


class BooleanSearchTests(unittest.TestCase):
    def test_signed_constraints_against_exhaustive_oracle(self):
        rng = random.Random(196)
        for _ in range(150):
            count = rng.randrange(1, 8)
            intervals, congruences = [], []
            for _ in range(rng.randrange(1, 7)):
                terms = {i: rng.randrange(-5, 6) for i in range(count)}
                low = rng.randrange(-8, 9)
                intervals.append((terms, low, low + rng.randrange(5)))
            for _ in range(rng.randrange(4)):
                modulus = rng.randrange(2, 8)
                terms = {i: rng.randrange(-5, 6) for i in range(count)}
                congruences.append((terms, modulus, rng.randrange(modulus)))

            def valid(values):
                return (all(low <= sum(a * values[i] for i, a in terms.items()) <= high
                            for terms, low, high in intervals)
                        and all(sum(a * values[i] for i, a in terms.items()) % modulus == target
                                for terms, modulus, target in congruences))

            expected = [values for values in product((0, 1), repeat=count) if valid(values)]
            solution, _, limited = _boolean_search(count, intervals, congruences, 10000)
            self.assertFalse(limited)
            self.assertEqual(solution is not None, bool(expected))
            if solution is not None:
                self.assertTrue(valid(solution))

    def test_budget_does_not_mean_infeasible(self):
        solution, nodes, limited = _boolean_search(2, [], [], 1)
        self.assertIsNone(solution)
        self.assertEqual(nodes, 1)
        self.assertTrue(limited)

    def test_complete_inconsistency_and_empty_constraint(self):
        solution, _, limited = _boolean_search(1, [({}, 1, 1)], [], 10)
        self.assertIsNone(solution)
        self.assertFalse(limited)


class CarryLayoutTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.examples = json.loads((Path(__file__).resolve().parents[1]
                                   / "results/known_examples.json").read_text())["known_examples"]
        example = next(e for e in cls.examples if e["base"] == 2)
        cls.layout = prepare_carry_layout(2, example["pattern"]["phases"])

    def test_reference_reconstruction_and_universal_certificate(self):
        result = solve_carry_layout(self.layout, 2, max_nodes=20000)
        self.assertEqual(result["status"], "finite_columns_feasible")
        self.assertTrue(result["scalar_replay_verified"])
        self.assertTrue(result["all_parameter_family_verified"])
        self.assertEqual(verify_affine_family(2, result["phases"])["status"],
                         "verified_symbolic_family")

    def test_limited_report_is_unresolved(self):
        result = solve_carry_layout(self.layout, 10, max_nodes=1)
        self.assertEqual(result["status"], "node_limit_reached")
        self.assertFalse(result["exhaustive_infeasibility"])
        self.assertFalse(result["all_parameter_family_verified"])

    def test_invalid_search_bounds(self):
        for base, limit in ((True, 10), (1, 10), (10, 0), (10, True)):
            with self.assertRaises(ValueError):
                solve_carry_layout(self.layout, base, max_nodes=limit)


if __name__ == "__main__":
    unittest.main()
