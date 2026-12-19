"""Exact block arithmetic, temporal-cycle pruning, and symbolic induction."""

from random import Random
import unittest

from lychrelf.exterior_block_lift import (
    base_six_period_twenty_block_profile, block_transition,
    certify_complementary_insertion, period_edge_core,
)


def digits(value, base):
    result = []
    while value:
        value, digit = divmod(value, base)
        result.append(digit)
    return result


class ExteriorBlockLiftTests(unittest.TestCase):
    def test_endpoint_block_arithmetic_matches_actual_reverse_add(self):
        random = Random(472)
        for base in (3, 4, 6):
            for width in (1, 2, 3):
                length = 2*width+2
                modulus = base**width
                for _ in range(400):
                    value = random.randrange(base**(length-1), base**length)
                    original = digits(value, base)
                    reverse = 0
                    for digit in original:
                        reverse = reverse*base+digit
                    result = value+reverse
                    result_length = len(digits(result, base))
                    state = value % modulus, value//base**(length-width)
                    target = result % modulus, result//base**(result_length-width)
                    allowed = {(edge[1], edge[2]) for edge in
                               (block_transition(base, width, state, 0), block_transition(base, width, state, 1))}
                    self.assertIn((target, result_length-length), allowed)

    def test_period_pruning_removes_wrong_cycle_lengths_and_bridges(self):
        edges = [(0, 1, 0, 0), (1, 0, 1, 0),
                 (2, 3, 0, 0), (3, 4, 0, 0), (4, 2, 1, 0),
                 (1, 2, 0, 0)]
        states, retained = period_edge_core(range(5), edges, 20)
        self.assertEqual(states, {0, 1})
        self.assertEqual(set(retained), set(edges[:2]))

    def test_three_digit_blocks_force_alternating_overflows(self):
        graph = base_six_period_twenty_block_profile(3)[-1]
        self.assertEqual(graph["retained_states"], 4)
        self.assertEqual(graph["retained_edges"], 5)
        self.assertEqual(set(graph["states"]), {(82, 194), (118, 194), (171, 57), (207, 57)})
        for left in graph["edges"]:
            for right in graph["edges"]:
                if left[1] == right[0]:
                    self.assertNotEqual(left[2], right[2])

    def test_full_affine_induction_and_corrupt_graph_rejection(self):
        graphs = base_six_period_twenty_block_profile(14)
        result = certify_complementary_insertion(graphs[11], graphs[12], graphs[13])
        self.assertTrue(result["all_block_widths_at_least_fourteen_covered"])
        self.assertEqual(result["candidate_templates"], 48816)
        self.assertEqual(result["affine_carry_range_checks"], 195264)
        self.assertTrue(all(r["low_inserted_digit"]+r["high_inserted_digit"] == 5
                            and r["low_inserted_digit"] != r["high_inserted_digit"]
                            for r in result["outer_prefix_classes"]))
        corrupt = dict(graphs[12], edges=graphs[12]["edges"][1:])
        with self.assertRaises(AssertionError):
            certify_complementary_insertion(graphs[11], corrupt, graphs[13])


if __name__ == "__main__":
    unittest.main()
