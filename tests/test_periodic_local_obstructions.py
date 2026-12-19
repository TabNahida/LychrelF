import json
from pathlib import Path
import unittest

from lychrelf.exterior_block_lift import block_transition, cyclic_edges
from lychrelf.periodic_local_obstructions import (
    alternating_exterior_graph, exterior_layers, increasing_ranks,
    positive_bulk_components, product_edges,
)


ROOT = Path(__file__).resolve().parents[1]


class PeriodicLocalObstructionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        data = json.loads((ROOT/"results/periodic_bulk_analysis.json").read_text())
        cls.bulk = {g["base"]: positive_bulk_components(g["recurrent_edges"])
                    for g in data["three_digit_graphs"]}

    def test_exterior_lift_matches_complete_enumeration(self):
        for base, maximum in ((2, 4), (3, 2)):
            for layer in exterior_layers(base, maximum):
                width = layer["width"]
                states = {(x, y) for x in range(base**width)
                          for y in range(base**(width-1), base**width)}
                edges = [block_transition(base, width, state, carry)
                         for state in states for carry in (0, 1)]
                states, edges = cyclic_edges(states, edges)
                self.assertEqual(layer["states"], sorted(states))
                self.assertEqual(layer["edges"], sorted(edges))

    def test_base_four_alternating_bulk_requires_second_outer_digit(self):
        component = self.bulk[4][5]
        self.assertEqual(component["states"][0], ((0, 1, 1), (1, 3, 1)))
        first, second = exterior_layers(4, 2)
        for layer, rejected in ((first, False), (second, True)):
            edges = product_edges(component, layer)
            ranks = increasing_ranks(len(component["states"])*len(layer["states"]), edges)
            self.assertEqual(ranks is not None, rejected)

    def test_binary_component_remains_open(self):
        component, exterior = self.bulk[2][0], exterior_layers(2, 3)[-1]
        self.assertIsNone(increasing_ranks(
            len(component["states"])*len(exterior["states"]), product_edges(component, exterior)))

    def test_alternating_bounds_against_literal_integer_trajectories(self):
        for base, width, bound in ((3, 3, 7), (4, 2, 11)):
            states, edges = alternating_exterior_graph(base, width)
            ranks = increasing_ranks(len(states), edges)
            self.assertIsNotNone(ranks)
            self.assertEqual(max(ranks), bound)
            for seed in range(base**(2*width-1), base**(2*width+1)):
                value, bits = seed, []
                for _ in range(bound+1):
                    work, reverse, length = value, 0, 0
                    while work:
                        work, digit = divmod(work, base)
                        reverse = reverse*base+digit
                        length += 1
                    value += reverse
                    bits.append(int(value >= base**length))
                self.assertTrue(any(a == b for a, b in zip(bits, bits[1:])))


if __name__ == "__main__":
    unittest.main()
