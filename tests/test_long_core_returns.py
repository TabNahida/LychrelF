import functools
import itertools
import unittest

from scripts.core_return_automaton import analyze_base, core_step
from scripts.long_core_return_automaton import (
    analyze, even_center, finish_middle, initial_states, scalar_return, transitions,
)
from scripts.validate_long_core_returns import (
    center as independent_center, inverse_edges,
    scalar_return as independent_scalar_return,
)


def graph_accepts(base, radius, digits, cache):
    if len(digits) < 2*radius-1:
        return scalar_return(base, radius, digits)
    states = {s for s in initial_states(base, radius) if s[2][0] == digits[-1]}
    width = len(digits)
    for depth in range(1, width//2+1):
        x, y = digits[-1-depth], digits[depth-1]
        targets = set()
        for state in states:
            for edge in cache(state):
                if edge[1:] != (x,y):
                    continue
                if width % 2 == 0 and depth == width//2:
                    if even_center(base, radius, state, edge):
                        return True
                else:
                    targets.add(edge[0])
        states = targets
    return any(finish_middle(base, radius, s) for s in states) if width % 2 else False


class LongCoreReturnTests(unittest.TestCase):
    def test_padding_preserves_definedness_and_commutes_with_map(self):
        for base in range(2,9):
            for width in range(4):
                for value in range(base**width):
                    padded = (base-1)*base**(width+1)+base*value
                    plain = core_step(value, base, width)
                    image = core_step(padded, base, width+2)
                    self.assertEqual(plain is None, image is None)
                    if plain:
                        self.assertEqual(image[0], base*plain[0]+base-1)
                        self.assertEqual(image[1], (base-1)*base**(width+2)+base*plain[1])

    def test_radius_one_exactly_recovers_old_graph_counts(self):
        for base in range(2,37):
            previous = analyze_base(base)
            current = analyze(base,1)
            self.assertTrue(current['complete_graph'])
            self.assertEqual(current['states_discovered'], previous['reachable_state_count'])
            self.assertEqual(current['edges'], previous['edge_count'])
            self.assertEqual(len(current['witnesses']),len(previous['representative_accepting_witnesses']))

    def test_both_center_parities_against_every_small_scalar_core(self):
        for base,radius,max_width in ((2,2,8),(3,2,5),(6,2,4),(2,3,8)):
            @functools.lru_cache(None)
            def edges(state):
                return tuple(transitions(base,radius,state))
            for width in range(0,max_width+1):
                for ds in itertools.product(range(base),repeat=width):
                    digits = list(ds)
                    expected = independent_scalar_return(base,radius,digits)
                    self.assertEqual(scalar_return(base,radius,digits),expected)
                    self.assertEqual(graph_accepts(base,radius,digits,edges),expected,
                                     (base,radius,digits))

    def test_inverse_edge_enumerator_and_columnwise_centers(self):
        for base,radius in ((2,1),(6,2),(14,2),(2,3)):
            states = set(initial_states(base,radius))
            for _ in range(2):
                next_states = set()
                for s in states:
                    generated = set(transitions(base,radius,s))
                    self.assertEqual(generated,inverse_edges(base,radius,s))
                    self.assertEqual(finish_middle(base,radius,s),independent_center(base,radius,s))
                    next_states.update(e[0] for e in generated)
                states = next_states

    def test_incomplete_graph_does_not_prove_nonexistence(self):
        report = analyze(14,2,max_states=1)
        self.assertFalse(report['complete_graph'])
        self.assertEqual(report['status'],'search_budget_exhausted')
        self.assertEqual(report['stop_reason'],'state_limit')

    def test_short_positive_remains_a_witness_in_limited_graph(self):
        report = analyze(2,2,max_states=1)
        self.assertFalse(report['complete_graph'])
        self.assertEqual(report['status'],'return_exists')
        self.assertIn([0,1],[w['digits_most_first'] for w in report['witnesses']])


if __name__ == '__main__':
    unittest.main()
