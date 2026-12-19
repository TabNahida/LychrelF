"""Independent scalar and graph checks of periodic interior constraints."""

from itertools import product
from random import Random
import unittest

from lychrelf.periodic_bulk import (
    bulk_successors, is_constant_state, periodic_bulk_graph,
    two_digit_recurrent_states,
)


def digits(value, base):
    result = []
    while value:
        value, digit = divmod(value, base)
        result.append(digit)
    return result


class PeriodicBulkTests(unittest.TestCase):
    def test_exact_two_digit_recurrent_language(self):
        for base in range(2, 11):
            graph = periodic_bulk_graph(base, 2)
            self.assertEqual(set(graph["recurrent_states"]), two_digit_recurrent_states(base))
            self.assertTrue(all(not edge[2] for edge in graph["recurrent_edges"]
                                if not is_constant_state(edge[0])))

    def test_every_overflow_absorbs_in_one_more_step(self):
        for base in range(2, 9):
            for digits4 in product(range(base), repeat=4):
                state = digits4[:2], digits4[2:]
                for edge in bulk_successors(base, state):
                    if edge[2]:
                        self.assertTrue(all(is_constant_state(next_edge[1])
                                            for next_edge in bulk_successors(base, edge[1])))

    def test_bulk_edges_against_literal_integer_addition(self):
        random = Random(202610193)
        for base in range(2, 12):
            for width in range(1, 4):
                for _ in range(50):
                    leading = [random.randrange(1, base)]+[random.randrange(base) for _ in range(3)]
                    left = [random.randrange(base) for _ in range(width)]
                    right = [random.randrange(base) for _ in range(width)]
                    middle = [random.randrange(base) for _ in range(5)]
                    trailing = [random.randrange(base) for _ in range(4)]
                    word = leading+left*20+middle+right*20+trailing
                    value = 0
                    for digit in word:
                        value = value*base+digit
                    reversed_value = 0
                    for digit in reversed(word):
                        reversed_value = reversed_value*base+digit
                    output = digits(value+reversed_value, base)
                    old = list(reversed(word))
                    offset = 8*width  # Beyond boundaries and one carry-settling period.
                    low = tuple(old[offset+i] for i in range(width))
                    high = tuple(old[-1-offset-i] for i in range(width))
                    target = (tuple(output[offset+i] for i in range(width)),
                              tuple(output[-1-offset-i] for i in range(width)))
                    choices = {(edge[1], edge[2]) for edge in bulk_successors(base, (low, high))}
                    self.assertIn((target, len(output)-len(old)), choices)

    def test_three_digit_positive_nonconstant_cycle(self):
        states = [((0, 0, 1), (0, 0, 1)), ((0, 0, 2), (2, 0, 0)),
                  ((2, 0, 2), (2, 2, 0)), ((0, 3, 2), (3, 0, 2))]
        overflows = (1, 1, 1, 0)
        for i, state in enumerate(states):
            self.assertFalse(is_constant_state(state))
            self.assertIn((states[(i+1) % len(states)], overflows[i]),
                          {(edge[1], edge[2]) for edge in bulk_successors(4, state)})

    def test_refuses_incomplete_graph_enumeration(self):
        with self.assertRaises(ValueError):
            periodic_bulk_graph(10, 3, max_states=1000)


if __name__ == "__main__":
    unittest.main()
