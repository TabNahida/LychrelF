"""Complete reconstruction and mutation controls for periodic carry interfaces."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest

from scripts.validate_base122_periodic_interfaces import (
    CERTIFICATE, GRAPH, check_bindings, check_graph, check_scope,
    parse_graphs, validate, verify_graph_bytes, verify_record,
)

ROOT = Path(__file__).resolve().parents[1]


class PeriodicInterfacesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
        cls.raw = gzip.decompress((ROOT/GRAPH).read_bytes())
        cls.graphs = parse_graphs(cls.raw)

    def test_complete_independent_reconstruction(self):
        report = validate(self.data, bindings=False)
        self.assertEqual(report['rank_zero_return_radii'], [4,4,4,4,30,13,9,6,8])
        self.assertTrue(report['periodic_limit_exclusion_for_every_finite_seed'])
        self.assertEqual(report['records'][-1]['vertices'], 179392)

    def test_missing_binary_edge_rejected(self):
        with self.assertRaises(AssertionError):
            verify_graph_bytes(self.raw[:-28])

    def test_changed_graph_byte_rejected(self):
        raw = bytearray(self.raw)
        raw[30] ^= 1
        with self.assertRaises(AssertionError):
            verify_graph_bytes(bytes(raw))

    def test_binary_truncation_rejected(self):
        with self.assertRaises(AssertionError):
            parse_graphs(self.raw[:-1])

    def test_lost_graph_vertex_rejected(self):
        p, roots, states, edges = deepcopy(self.graphs[1])
        states.pop()
        with self.assertRaises(AssertionError):
            check_graph((p, roots, states, edges))

    def test_missing_root_branch_rejected(self):
        p, roots, states, edges = deepcopy(self.graphs[1])
        roots.pop()
        with self.assertRaises(AssertionError):
            check_graph((p, roots, states, edges))

    def test_changed_dead_rank_rejected(self):
        p, roots, states, edges = deepcopy(self.graphs[1])
        v = next(i for i, (_, rank) in enumerate(states) if rank == 0)
        states[v] = (states[v][0], 1)
        with self.assertRaises(AssertionError):
            check_graph((p, roots, states, edges))

    def test_changed_phase_rotation_rejected(self):
        p, roots, states, edges = deepcopy(self.graphs[1])
        source, target, word, rotation = edges[0]
        edges[0] = (source, target, word, 1-rotation)
        edges.sort()
        with self.assertRaises(AssertionError):
            check_graph((p, roots, states, edges))

    def test_changed_phase_symbol_rejected(self):
        p, roots, states, edges = deepcopy(self.graphs[1])
        source, target, word, rotation = edges[0]
        edges[0] = (source, target, word ^ 1, rotation)
        edges.sort()
        with self.assertRaises(AssertionError):
            check_graph((p, roots, states, edges))

    def test_corrupted_mask_layer_rejected(self):
        saved = deepcopy(self.data['records'][1])
        saved['complete_prefix_mask_layers'][2][0][1] ^= 1
        with self.assertRaises(AssertionError):
            verify_record(saved, self.graphs[1])

    def test_omitted_mask_configuration_rejected(self):
        saved = deepcopy(self.data['records'][1])
        saved['complete_prefix_mask_layers'][4].pop()
        with self.assertRaises(AssertionError):
            verify_record(saved, self.graphs[1])

    def test_forged_selected_rank_rejected(self):
        saved = deepcopy(self.data['records'][1])
        saved['rank_zero_maximum_remaining_rank'] = 0
        with self.assertRaises(AssertionError):
            verify_record(saved, self.graphs[1])

    def test_lower_return_radius_rejected(self):
        saved = deepcopy(self.data['records'][1])
        saved['rank_zero_return_radius'] = 3
        with self.assertRaises(AssertionError):
            verify_record(saved, self.graphs[1])

    def test_weaker_source_width_rejected(self):
        saved = deepcopy(self.data['records'][1])
        saved['rank_zero_minimum_source_width'] = 7
        with self.assertRaises(AssertionError):
            verify_record(saved, self.graphs[1])

    def test_scope_mutations_rejected(self):
        mutations = {
            'rank_zero_return_requires_exact_image_language_L': False,
            'rank_zero_return_requires_padding_rank_zero': False,
            'finite_return_requires_all_p_maps_defined': False,
            'finite_return_source_width_at_least_twice_radius': False,
            'arbitrary_rank_return_requires_exact_image_language_L': False,
            'arbitrary_rank_return_radius': '4*r+D_p+1',
            'general_prefix_forcing_radius': 'h+D_p',
            'uniform_stabilization_time_required': True,
            'periodic_limit_definition': 'some unbounded sequence of times returns',
            'completed_periods': list(range(1, 11)),
            'all_exterior_branch_roots_included': False,
            'central_closure_used_in_graph': True,
        }
        for key, value in mutations.items():
            with self.subTest(key=key), self.assertRaises(AssertionError):
                check_scope(dict(self.data, **{key: value}))

    def test_overclaims_rejected(self):
        for key in ('period_above_nine_excluded', 'aperiodic_limits_excluded',
                    'all_width_termination_asserted', 'finite_center_acceptance_inferred',
                    'bounds_claimed_sharp_for_actual_centers',
                    'ordinary_lychrel_existence_asserted'):
            with self.subTest(key=key), self.assertRaises(AssertionError):
                check_scope(dict(self.data, **{key: True}))

    def test_changed_source_hash_rejected(self):
        data = deepcopy(self.data)
        data['source_hashes']['scripts/base122_periodic_interfaces_check.cpp'] = '0'*64
        with self.assertRaises(AssertionError):
            check_bindings(data)

    def test_changed_graph_digest_rejected(self):
        data = deepcopy(self.data)
        data['graph_uncompressed_digest']['hex'] = '0'*64
        with self.assertRaises(AssertionError):
            validate(data, bindings=False)


if __name__ == '__main__':
    unittest.main()
