"""Critical graph equality and exact finite-period return-word grammar."""

from itertools import product
import unittest

from lychrelf.exterior_automaton import exterior_pattern_admits_cycle
from lychrelf.exterior_equality import base_six_upper_bound_words, exterior_critical_components
from lychrelf.one_run_periods import _validated, boundary_edges


class ExteriorEqualityTests(unittest.TestCase):
    def test_cyclic_critical_graph_has_only_two_components(self):
        graph = exterior_critical_components(6, -2, 1)
        self.assertEqual(len(graph["zero_reduced_cost_edges"]), 30)
        self.assertEqual(graph["cyclic_edge_count"], 17)
        self.assertEqual(sorted(len(c["states"]) for c in graph["cyclic_components"]), [2, 8])
        with self.assertRaises(ValueError):
            exterior_critical_components(6, -3, 1)

    def test_grammar_matches_complete_small_endpoint_languages(self):
        for period in (2, 4, 6, 8, 10, 12):
            report = base_six_upper_bound_words(period, bulk_period=1)
            representatives = {row["word"] for row in report["representatives"]}
            expected = {min(word[i:]+word[:i] for i in range(period))
                        for word in product((0, 1), repeat=period)
                        if sum(word)*2 == period and exterior_pattern_admits_cycle(6, word)}
            self.assertEqual(representatives, expected)

    def test_period_twenty_counts_and_alignment(self):
        report = base_six_upper_bound_words(20)
        self.assertEqual(report["anchored_word_count"], 125)
        self.assertEqual(report["all_cyclic_word_count"], 886)
        self.assertEqual(report["unrestricted_rotation_class_count"], 48)
        self.assertEqual(report["bulk_preserving_representative_count"], 182)
        alternating = [r for r in report["representatives"] if r["witness"]["kind"] == "alternating"]
        self.assertEqual(len(alternating), 2)
        self.assertTrue(all(r["primitive_overflow_period"] == 2 for r in alternating))
        self.assertFalse(report["full_interior_carry_closure_decided"])

    def test_critical_walks_recover_all_first_layer_carries(self):
        graph = exterior_critical_components(6, -2, 1)
        edges = [edge for component in graph["cyclic_components"] for edge in component["edges"]]
        states = {edge["source"] for edge in edges}
        for period in (4, 8):
            for pattern in product((0, 1), repeat=period):
                if sum(pattern)*2 != period:
                    continue
                _, overflow, _ = _validated(6, (1, 2, 4, 3)*(period//4), pattern, 1)
                anchors = [i for i in range(period) if overflow[(i-1) % period]]
                actual = set()
                for start in states:
                    if start[1] != 1:
                        continue
                    frontier = [(start, ())]
                    for bit in overflow:
                        frontier = [(edge["target"], path+(edge,)) for state, path in frontier
                                    for edge in edges if edge["source"] == state and edge["overflow"] == bit]
                    for target, path in frontier:
                        if target != start:
                            continue
                        xs = tuple(edge["source"][0] for edge in path)
                        ys = tuple(edge["source"][1] for edge in path)
                        lows = tuple((x+y)//6 for x, y in zip(xs, ys))
                        highs = tuple(edge["interior_high_carry"] for edge in path)
                        outputs = tuple(xs[i]+ys[i]+highs[i]-6*overflow[i] for i in range(period))
                        state = lows+highs+tuple(outputs[(i-1) % period] for i in anchors)
                        mismatch = sum(int(x != y) << i for i, (x, y) in enumerate(zip(xs, ys)))
                        actual.add((state, mismatch, xs, ys))
                initial = (0,)*period+overflow+(1,)*sum(overflow)
                expected = {(edge["target_state"], edge["mismatch_mask"], edge["low_digits"], edge["high_digits"])
                            for edge in boundary_edges(6, overflow, initial, first_layer=True)}
                self.assertEqual(actual, expected)


if __name__ == "__main__":
    unittest.main()
