import unittest

from lychrelf.binary_minimum_growth import (
    TEMPLATE_EDGES, complete_alternating_core, template_states, universal_lift_certificate,
)
from lychrelf.exterior_block_lift import reverse_fixed


class BinaryMinimumGrowthTests(unittest.TestCase):
    def test_formula_matches_complete_small_graphs(self):
        for width in (4, 5, 6):
            graph, states = complete_alternating_core(width), template_states(width)
            self.assertEqual(graph["states"], sorted(states))
            self.assertEqual(set(graph["edges"]),
                             {(states[s], states[t], delta, q) for s, t, delta, q in TEMPLATE_EDGES})

    def test_symbolic_induction_and_two_layer_forcing(self):
        proof = universal_lift_certificate()
        self.assertEqual(len(proof["range_checks"]), 96)
        self.assertEqual(len(proof["raw_edges"]), 28)
        self.assertEqual(proof["two_layer_projection"], [0, 0, 0, 5, 5, 5])
        self.assertEqual(proof["isolated_candidate_coincidences_for_P_at_least_four"], [])

    def test_known_positive_family_has_the_forced_tails(self):
        for width in (4, 8, 16):
            # The previously certified center construction: 101 1^k 101 0^k 000.
            repeats = width+3
            word = "101"+"1"*repeats+"101"+"0"*repeats+"000"
            value = int(word, 2)
            for step in range(8):
                length = value.bit_length()
                phase = step % 2
                actual = phase, value % 2**width, value >> (length-width)
                self.assertEqual(actual, template_states(width)[0 if not phase else 5])
                following = value+reverse_fixed(value, 2, length)
                self.assertEqual(following.bit_length()-length, phase)
                value = following


if __name__ == "__main__":
    unittest.main()
