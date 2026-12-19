"""Mutation checks for complete prefix graphs and finite escape claims."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from scripts.validate_base122_recurrent_centers import (
    check_scope, validate, verify_boundaries, verify_layers, verify_padding_paths, verify_quotient,
)


class Base122RecurrentCentersTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = Path(__file__).resolve().parents[1]
        cls.data = json.loads(gzip.decompress((root/'results/base122_recurrent_centers_certificate.json.gz').read_bytes()))
        cls.live, _ = verify_layers(cls.data['prefix_layers'])

    def test_independent_reconstruction(self):
        report = validate(self.data)
        self.assertEqual(report['dead_prefix_quotient']['maximum_rank'], 27)
        self.assertEqual(report['literal_padding_controls'], 30014)
        self.assertEqual(report['broad_boundary_sources'], 366)

    def test_missing_generated_carry_arc_is_rejected(self):
        layers = copy.deepcopy(self.data['prefix_layers'])
        layers[2]['generated_arcs'].pop()
        with self.assertRaises(AssertionError):
            verify_layers(layers)

    def test_invented_live_prefix_is_rejected(self):
        layers = copy.deepcopy(self.data['prefix_layers'])
        layers[3]['live_vertices'].append([199, 109, 129, 115])
        with self.assertRaises(AssertionError):
            verify_layers(layers)

    def test_missing_escape_edge_is_rejected(self):
        graph = copy.deepcopy(self.data['dead_prefix_quotient'])
        graph['edges'].pop()
        with self.assertRaises(AssertionError):
            verify_quotient(graph, self.live)

    def test_incorrect_departure_rank_is_rejected(self):
        graph = copy.deepcopy(self.data['dead_prefix_quotient'])
        graph['ranks'][graph['departure_index']] -= 1
        with self.assertRaises(AssertionError):
            verify_quotient(graph, self.live)

    def test_missing_inner_carry_zero_is_rejected(self):
        data = copy.deepcopy(self.data)
        endpoints = data['stationary_padding_paths'][1]['layers'][-1]
        data['stationary_padding_paths'][1]['layers'][-1] = [row for row in endpoints if row[1][3] != 0]
        with self.assertRaises(AssertionError):
            verify_padding_paths(data)

    def test_corrupt_literal_boundary_failure_is_rejected(self):
        census = copy.deepcopy(self.data['boundary_census'])
        census[0]['sources'][0]['terminal'][0] += 1
        with self.assertRaises(AssertionError):
            verify_boundaries(census)

    def test_stronger_unproved_scope_is_rejected(self):
        for field in ('all_width_termination_asserted', 'unclosed_graph_paths_asserted_realizable',
                      'finite_center_infinite_orbit_asserted', 'ordinary_lychrel_existence_asserted'):
            with self.subTest(field=field), self.assertRaises(AssertionError):
                check_scope(dict(self.data, **{field: True}))


if __name__ == '__main__':
    unittest.main()
