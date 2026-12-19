"""Mutation controls for complete graphs, finite heads, and theorem scopes."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest
from lychrelf.eventual_temporal_buffers import SPECS, guaranteed_maps, ray_prefix
from scripts.validate_eventual_temporal_buffers import (
    check_buffer, check_center_probe, check_growth_restriction, check_two_phase, plateau, validate,
)


class EventualTemporalBufferTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).resolve().parents[1]/'results/eventual_temporal_buffers_certificate.json.gz'
        cls.data = json.loads(gzip.decompress(path.read_bytes()))

    def test_complete_independent_graph_reconstruction(self):
        result = validate(self.data, controls=False)
        self.assertEqual(result['odd_bases_with_unbounded_finite_plateaus'], [19, 25, 29, 35])

    def test_omitted_composed_edge_is_rejected(self):
        graph = deepcopy(self.data['complete_two_phase_graphs'][16])
        graph['edges'].pop()
        with self.assertRaises(AssertionError):
            check_two_phase(graph)

    def test_omitted_incorrect_output_edge_is_rejected(self):
        graph = deepcopy(self.data['buffer_graphs'][0])
        graph['edges'].pop(graph['incorrect_output_edges'][0])
        with self.assertRaises(AssertionError):
            check_buffer(graph, SPECS[0], 0)

    def test_periodic_tail_cannot_replace_the_finite_head(self):
        graph = deepcopy(self.data['buffer_graphs'][0])
        graph['preperiod'] = 0
        with self.assertRaises(AssertionError):
            check_buffer(graph, SPECS[0], 0)
        self.assertEqual(ray_prefix(SPECS[0], 0, 23)[17:], (20, 13, 27, 20, 13, 27))

    def test_understated_loss_is_rejected(self):
        graph = deepcopy(self.data['buffer_graphs'][1])
        graph['prefix_pairs_lost_per_map'] = 1
        with self.assertRaises(AssertionError):
            check_buffer(graph, SPECS[0], 1)

    def test_false_rank_is_rejected(self):
        graph = deepcopy(self.data['buffer_graphs'][1])
        next(row for row in graph['incorrect_continuation_ranks'] if row[1] > 0)[1] = 0
        with self.assertRaises(AssertionError):
            check_buffer(graph, SPECS[0], 1)

    def test_scope_escalations_are_rejected(self):
        for field in ('one_fixed_finite_seed_infinite_survival_asserted',
                      'ordinary_lychrel_existence_asserted', 'all_odd_base_core_termination_asserted'):
            data = deepcopy(self.data)
            data[field] = True
            with self.assertRaises(AssertionError):
                validate(data, controls=False, hashes=False)

    def test_growth_period_is_only_a_necessary_restriction(self):
        row = deepcopy(self.data['base19_growth_return_restriction'])
        self.assertEqual(check_growth_restriction(row)['necessary_map_period_divisible_by'], 18)
        row['necessary_only'] = False
        with self.assertRaises(AssertionError):
            check_growth_restriction(row)

    def test_duration_formula_includes_the_last_defined_map(self):
        for spec in SPECS:
            losses = spec['losses']
            for phase in (0, 1):
                for pairs in range(1, 200):
                    remaining, current, maps = pairs, phase, 0
                    while remaining > 0:
                        remaining -= losses[current]
                        current = 1-current
                        maps += 1
                    self.assertEqual(guaranteed_maps(pairs, losses, phase), maps)

    def test_fixed_count_query_cannot_claim_all_tail_counts(self):
        probe = deepcopy(self.data['base19_center_probe'])
        probe['all_tail_counts_asserted'] = True
        with self.assertRaises(AssertionError):
            check_center_probe(probe, replay=False)

    def test_finite_growth_transition_cannot_be_omitted(self):
        probe = deepcopy(self.data['base19_center_probe'])
        probe['rows'][-1]['transitions'].pop()
        with self.assertRaises(AssertionError):
            check_center_probe(probe, replay=False)

    def test_integer_reversal_retains_zero_padding(self):
        from scripts.validate_stationary_plateau_buffers import plateau as frozen_plateau
        for base in (4, 6, 19, 35):
            for width in range(4):
                for value in (0, min(1, base**width-1), base**width//2, base**width-1):
                    self.assertEqual(plateau(value, width, base), frozen_plateau(value, width, base))

    def test_invalid_counts_are_rejected(self):
        for value in (True, -1, 1.5):
            with self.assertRaises(ValueError):
                ray_prefix(SPECS[0], 0, value)
        for value in (True, 0, -1):
            with self.assertRaises(ValueError):
                guaranteed_maps(value, [1, 2])


if __name__ == '__main__':
    unittest.main()
