"""Growth-exact pruning and the uniform-bulk boundary closure criterion."""

from random import Random
import unittest

from lychrelf.exterior_block_lift import block_transition, reverse_fixed
from lychrelf.exterior_growth_lift import (
    ExplorationCap, base_six_period_twenty_four_profile, constant_bulk_closure,
    constant_bulk_edges, cost_period_edge_core, lift_growth_block_graph,
    period_twenty_four_endpoint_structure,
)


def brute_cycle_edges(edges, period, budget):
    retained = set()
    outgoing = {}
    for edge in edges:
        outgoing.setdefault(edge[0], []).append(edge)
    def visit(start, state, path, cost):
        if len(path) == period:
            if state == start and cost == budget:
                retained.update(path)
            return
        for edge in outgoing.get(state, []):
            if cost+edge[2] <= budget:
                visit(start, edge[1], path+[edge], cost+edge[2])
    for state in outgoing:
        visit(state, state, [], 0)
    return retained


class ExteriorGrowthLiftTests(unittest.TestCase):
    def test_cost_pruning_matches_exhaustive_small_graph_walks(self):
        universe = [(s, t, cost, 0) for s in range(2) for t in range(2) for cost in range(2)]
        for mask in range(1 << len(universe)):
            edges = [edge for index, edge in enumerate(universe) if mask >> index & 1]
            for period, budget in ((1, 0), (2, 1), (3, 1), (4, 2)):
                _, kept = cost_period_edge_core(range(2), edges, period, budget, lambda e: e[2])
                self.assertEqual(set(kept), brute_cycle_edges(edges, period, budget))
                _, twice = cost_period_edge_core(range(2), kept, period, budget, lambda e: e[2])
                self.assertEqual(kept, twice)

    def test_growth_filter_does_not_keep_alternating_maximum_growth_cycles(self):
        edges = [(0, 1, 0, 0), (1, 0, 1, 0)]
        # Every edge has cost zero under a suitable upper-growth potential;
        # it cannot spend the required positive budget four.
        self.assertEqual(cost_period_edge_core(range(2), edges, 24, 4, lambda e: 0), (set(), []))

    def test_bulk_criterion_is_equivalent_to_literal_reverse_add(self):
        random = Random(2410)
        for width in (1, 2, 3):
            modulus = 6**width
            for _ in range(120):
                state = random.randrange(modulus), random.randrange(modulus//6, modulus)
                edges = [block_transition(6, width, state, carry) for carry in (0, 1)]
                compatible = set(constant_bulk_edges({"width": width, "edges": edges}))
                for phase, digit in enumerate((1, 2, 4, 3)):
                    for run in (1, 2, 5):
                        bulk = digit*(6**run-1)//5
                        original = state[1]*6**(run+width)+bulk*modulus+state[0]
                        total = original+reverse_fixed(original, 6, 2*width+run)
                        for edge in edges:
                            _, target, delta, carry = edge
                            next_digit = (1, 2, 4, 3)[(phase+1) % 4]
                            expected = (target[1]*6**(run+delta+width)
                                        +next_digit*(6**(run+delta)-1)//5*modulus+target[0])
                            wrapped = ((state, phase), (target, (phase+1) % 4), delta, carry)
                            # Overflow truncation can hide a wrong carry label
                            # in the endpoint pair, so check the actual carry.
                            self.assertEqual(wrapped in compatible,
                                             total == expected and carry == 2*digit//6)

    def test_small_profile_and_bulk_closure(self):
        result = base_six_period_twenty_four_profile(3)
        self.assertEqual([(r["retained_states"], r["retained_edges"]) for r in result["graphs"]],
                         [(14, 28), (145, 289), (970, 1843)])
        self.assertTrue(all(constant_bulk_closure(row)["retained_edges"] == 0 for row in result["graphs"]))
        structure = period_twenty_four_endpoint_structure(result["graphs"][0])
        self.assertEqual(structure["retained_costs"], [0, 1])
        self.assertEqual(len(structure["unit_cost_edges"]), 4)
        self.assertEqual(structure["rooted_labelled_walks_by_positive_edge_count"],
                         [{"positive_edges": 4, "walks": 6623232}])

    def test_caps_stop_before_expansion(self):
        with self.assertRaises(ExplorationCap):
            lift_growth_block_graph(2, {(0, 1)}, [], max_candidate_states=35)
        result = base_six_period_twenty_four_profile(2, max_candidate_states=500)
        self.assertEqual(len(result["graphs"]), 1)
        self.assertEqual(result["stop"]["requested_width"], 2)


if __name__ == "__main__":
    unittest.main()
