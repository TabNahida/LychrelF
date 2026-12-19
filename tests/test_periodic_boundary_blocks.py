"""Literal finite-word checks for periodic boundary and center interfaces."""

from fractions import Fraction
from random import Random
import unittest

from lychrelf.exterior_block_lift import block_transition, reverse_fixed
from lychrelf.periodic_bulk import bulk_successors
from lychrelf.periodic_boundary_blocks import (
    BoundaryGraphCap, bulk_words, center_step, compatible_interface_edges,
    center_return_test, family_coefficients, lift_joint_graph, positive_cycle_core, word_value,
)
from lychrelf.periodic_polynomial_orbits import explore_periodic_polynomial


def full_word_value(base, width, state, center, center_width, repeats):
    high, low = bulk_words(state, width)
    bulk_length = repeats*len(high)
    return (state[2]*base**(2*bulk_length+center_width+width)
            +word_value(high*repeats, base)*base**(bulk_length+center_width+width)
            +center*base**(bulk_length+width)
            +word_value(low*repeats, base)*base**width+state[1])


class PeriodicBoundaryBlockTests(unittest.TestCase):
    def test_positive_core_keeps_repeated_closed_witnesses(self):
        edges = [(0, 1, 0, ()), (1, 0, 0, ()), (1, 2, 1, ()), (2, 1, 0, ()),
                 (3, 3, 0, ()), (2, 3, 0, ())]
        states, kept = positive_cycle_core(range(4), edges)
        self.assertEqual(states, {0, 1, 2})
        self.assertEqual(set(kept), set(edges[:4]))

    def test_interfaces_and_center_map_against_literal_words(self):
        random = Random(243003)
        accepted = rejected = 0
        for base in (2, 3, 4, 6):
            for period in (1, 2, 3, 4):
                for width in (1, 2):
                    for _ in range(60):
                        low = tuple(random.randrange(base) for _ in range(period))
                        high = tuple(random.randrange(base) for _ in range(period))
                        x, y = random.randrange(base**width), random.randrange(base**(width-1), base**width)
                        source = (low, high), x, y
                        center_width = random.randrange(4)
                        center = random.randrange(base**center_width)
                        repeats = 4
                        original = full_word_value(base, width, source, center, center_width, repeats)
                        length = 2*width+2*period*repeats+center_width
                        actual = original+reverse_fixed(original, base, length)
                        # Determine actual high boundary carry from literal columns.
                        digits = [(original//base**i) % base for i in range(length)]
                        carries = [0]
                        for a, b in zip(digits, digits[::-1]):
                            carries.append((a+b+carries[-1])//base)
                        edges = []
                        for _, target_bulk, delta, outside in bulk_successors(base, (low, high)):
                            for h in (0, 1):
                                _, (x1, y1), block_delta, _ = block_transition(base, width, (x, y), h)
                                if delta == block_delta:
                                    edges.append((source, (target_bulk, x1, y1), delta, (h,)+outside))
                        compatible = set(compatible_interface_edges({"base": base, "width": width, "edges": edges}))
                        for edge in edges:
                            result = center_step(base, width, edge, center, center_width)
                            if result is None:
                                continue
                            next_center, next_width = result
                            expected = full_word_value(base, width, edge[1], next_center, next_width, repeats)
                            actual_h = carries[length-width]
                            matches = actual == expected and edge[3][0] == actual_h
                            self.assertEqual(edge in compatible, matches)
                            accepted += int(matches)
                            rejected += int(not matches)
                        coefficients = family_coefficients(base, width, source, center, center_width)
                        q = base**(period*repeats)
                        value = coefficients[0]*q*q+coefficients[1]*q+coefficients[2]
                        self.assertEqual(value, Fraction(original))
        self.assertGreater(accepted, 100)
        self.assertGreater(rejected, 100)

    def test_candidate_cap_is_enforced_before_lifting(self):
        state = (((0, 0, 1), (0, 0, 1)), 0, 1)
        graph = {"base": 4, "width": 1, "states": [state], "edges": []}
        with self.assertRaises(BoundaryGraphCap):
            lift_joint_graph(graph, max_candidates=15)

    def test_center_synthesis_recovers_a_known_binary_family(self):
        a = (((0,), (1,)), 0, 5)
        b = (((1,), (0,)), 5, 6)
        cycle = ((a, b, 0, (1, 0, 1)), (b, a, 1, (0, 1, 0)))
        closure = center_return_test(2, 3, cycle, 5, 3)
        self.assertEqual(closure["status"], "exact_center_return")
        self.assertEqual(closure["cycle_repetitions"], 2)
        self.assertEqual(closure["actual_center"], 26)  # 101 -> 1 101 0.
        coefficients = family_coefficients(2, 3, a, 5, 3)
        proof = explore_periodic_polynomial(2, coefficients, word_width=1, max_steps=4)
        self.assertEqual(proof["status"], "verified_periodic_polynomial_family")
        self.assertEqual(proof["cycle"]["period"], 4)


if __name__ == "__main__":
    unittest.main()
