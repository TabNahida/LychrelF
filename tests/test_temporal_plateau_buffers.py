"""Complete graph checks and rejection of unsupported temporal-buffer claims."""
import copy
import gzip
import json
from pathlib import Path
import unittest
from lychrelf.temporal_plateau_buffers import guaranteed_maps, temporal_graph
from scripts.validate_temporal_plateau_buffers import (
    validate, verify_buffer, verify_contract, verify_period_two,
)
ROOT = Path(__file__).resolve().parents[1]


class TemporalPlateauBufferTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = json.loads(gzip.decompress(
            (ROOT/'results/temporal_plateau_buffers_certificate.json.gz').read_bytes()))

    def test_complete_independent_graphs_and_centers(self):
        result = validate(self.certificate)
        self.assertEqual(result['status'], 'passed')
        self.assertEqual(result['preserved_non_overview_bindings'], 1040)
        self.assertTrue(result['unbounded_finite_plateau_proved'])
        self.assertFalse(result['one_fixed_finite_seed_infinite_survival_asserted'])

    def test_missing_period_two_edge_is_rejected(self):
        graph = copy.deepcopy(self.certificate['two_phase_obstruction'])
        graph['edges'].pop()
        with self.assertRaises(AssertionError):
            verify_period_two(graph)

    def test_missing_incorrect_buffer_edge_is_rejected(self):
        graph = copy.deepcopy(self.certificate['buffer_graphs'][2])
        del graph['edges'][graph['incorrect_output_edges'][0]]
        with self.assertRaises(AssertionError):
            verify_buffer(graph, 2)

    def test_altered_emitted_sum_is_rejected(self):
        graph = copy.deepcopy(self.certificate['buffer_graphs'][0])
        graph['edges'][0][2] = (graph['edges'][0][2]+1) % 11
        with self.assertRaises(AssertionError):
            verify_buffer(graph, 0)

    def test_understated_inward_ambiguity_is_rejected(self):
        graph = copy.deepcopy(self.certificate['buffer_graphs'][2])
        row = next(row for row in graph['incorrect_continuation_ranks'] if row[1] == 2)
        row[1] = 1
        with self.assertRaises(AssertionError):
            verify_buffer(graph, 2)

    def test_insufficient_prefix_loss_is_rejected(self):
        graph = copy.deepcopy(self.certificate['buffer_graphs'][2])
        graph['prefix_pairs_lost_per_map'] = 2
        with self.assertRaises(AssertionError):
            verify_buffer(graph, 2)

    def test_infinite_seed_and_diagnostic_proof_overclaims_are_rejected(self):
        for key in ('one_fixed_finite_seed_infinite_survival_asserted',
                    'ordinary_lychrel_existence_asserted', 'higher_period_diagnostics_used_as_proof'):
            with self.subTest(key=key):
                data = copy.deepcopy(self.certificate)
                data[key] = True
                with self.assertRaises(AssertionError):
                    verify_contract(data)

    def test_duration_formula_matches_repeated_losses(self):
        losses = [2, 2, 3]
        for initial_phase in range(3):
            for pairs in range(1, 101):
                phase, remaining, steps = initial_phase, pairs, 0
                while remaining > 0:
                    remaining -= losses[phase]
                    phase = (phase+1) % 3
                    steps += 1
                self.assertEqual(guaranteed_maps(pairs, initial_phase), steps)
        for pairs, phase in ((0, 0), (True, 0), (3.0, 0), (1, -1), (1, 3), (1, True)):
            with self.subTest(pairs=pairs, phase=phase), self.assertRaises(ValueError):
                guaranteed_maps(pairs, phase)

    def test_state_cap_is_explicitly_incomplete(self):
        graph = temporal_graph(6, 2, state_cap=4)
        self.assertFalse(graph['complete'])
        self.assertEqual(graph['status'], 'state_cap_incomplete')
        self.assertNotIn('cyclic_vertices', graph)


if __name__ == '__main__':
    unittest.main()
