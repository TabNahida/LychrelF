"""Exact-language, defect-boundary, and certificate tampering regressions."""
from copy import deepcopy
import gzip
from itertools import product
import json
from pathlib import Path
import unittest

from lychrelf.critical_odd_growth import LanguageDAG
from lychrelf.odd_repeated_preimage_strips import (
    candidate_states, defect_heights, fixed_word_graph, inverse_edges,
    language_root, residue_lifts, second_predecessor_graph, switching_witness,
)
from scripts.validate_odd_repeated_preimage_strips import (
    forward_columns, verify_base, verify_escape_systems,
)


ROOT = Path(__file__).resolve().parents[1]


class OddRepeatedPreimageStripsTests(unittest.TestCase):
    def test_candidate_state_counts_include_both_extreme_lifts(self):
        for base in (3, 5, 51, 767, 10**40+1):
            self.assertEqual(residue_lifts(base, base), (-1, base))
            for residue, count in ((0, 12), (1, 16), (base-2, 16),
                                   (base-1, 12), (base, 8)):
                states = candidate_states(base, residue)
                self.assertEqual(len(states), count)
                self.assertEqual(len(set(states)), count)
                self.assertTrue(all((p+e-f) % (base+1) == residue for a, d, e, f, p in states))

    def test_exact_edges_against_forward_input_enumeration(self):
        for base in (3, 5, 9):
            for flags in product((0, 1), repeat=4):
                for pending in range(base):
                    state = flags+(pending,)
                    expected = forward_columns(base, state)
                    for output in range(2*base-1):
                        self.assertEqual(inverse_edges(base, state, output), expected.get(output, ()))

    def test_fixed_word_layer_bound_and_rejected_lift_shortcut(self):
        for word in product(range(5), repeat=3):
            graph = fixed_word_graph(3, word)
            self.assertTrue(all(len(layer) <= 16 for layer in graph['layers']))
        graph = fixed_word_graph(5, [8])
        self.assertEqual(graph['residues'], [1, 1])
        self.assertEqual(graph['layers'][-1], [])

    def test_defect_height_congruences(self):
        for base in range(5, 32, 2):
            for reference in range(base):
                for residue in (0, base-1, base):
                    condition = defect_heights(base, reference, residue)
                    for height in range(-2*base, 2*base+1):
                        expected = (reference+(base//2)*height) % (base+1) == residue
                        actual = condition is not None and height % condition[0] == condition[1]
                        self.assertEqual(actual, expected)

    def test_three_heights_and_exact_composed_languages(self):
        for base in (5, 9, 51, 65, 75, 147, 767):
            for avoid in (False, True):
                graph = second_predecessor_graph(base, avoid)
                self.assertTrue(all(h in (-1, 0, 1) for layer in graph['layers'] for h, _, _, _ in layer))
                self.assertLessEqual(sum(map(len, graph['layers'])), graph['total_state_bound'])
                dag = LanguageDAG(base)
                stationary = dag.singleton(graph['pattern'])
                first = dag.preimage(stationary)
                expected = dag.preimage(dag.difference(first, stationary) if avoid else first)
                self.assertEqual(language_root(graph, dag), expected)
        for name in ('union', 'difference', 'count', 'preimage', 'finite_preimage'):
            getattr(LanguageDAG, name).cache_clear()

    def test_unbounded_escape_systems(self):
        self.assertEqual(verify_escape_systems(), 64)

    def test_switches_do_not_predict_rank_above_two(self):
        self.assertIsNotNone(switching_witness(second_predecessor_graph(75, True), 'first'))
        self.assertIsNotNone(switching_witness(second_predecessor_graph(147, True), 'first'))
        self.assertIsNone(switching_witness(second_predecessor_graph(65, True), 'first'))
        self.assertIsNotNone(switching_witness(second_predecessor_graph(5, True), 'second'))

    def test_independent_graph_checks_and_missing_edge_detection(self):
        data = json.loads(gzip.decompress((ROOT/'results/odd_repeated_preimage_strips_certificate.json.gz').read_bytes()))
        rows = {row['base']: row for row in data['bases']}
        for base in (5, 51, 65, 767):
            verify_base(rows[base])
        changed = deepcopy(rows[51])
        changed['controls'][0]['edges'] -= 1
        with self.assertRaises(AssertionError):
            verify_base(changed)

    def test_false_switch_witness_and_landmark_detection(self):
        data = json.loads(gzip.decompress((ROOT/'results/odd_repeated_preimage_strips_certificate.json.gz').read_bytes()))
        row = next(row for row in data['bases'] if row['base'] == 51)
        changed = deepcopy(row)
        changed['controls'][1]['switch_witnesses']['first']['states'][0][0] = 2
        with self.assertRaises(AssertionError):
            verify_base(changed)
        changed = deepcopy(row)
        changed['candidate_switch_landmarks'].pop()
        with self.assertRaises(AssertionError):
            verify_base(changed)


if __name__ == '__main__':
    unittest.main()
