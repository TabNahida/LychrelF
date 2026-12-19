"""Adversarial checks for complete branch retention and conditional stripping."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from scripts.validate_base26_recurrent_centers import (
    check_scope, validate, verify_graph, verify_trajectory,
)


class Base26RecurrentCentersTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).resolve().parents[1]/'results/base26_recurrent_centers_certificate.json.gz'
        cls.data = json.loads(gzip.decompress(path.read_bytes()))

    def test_independent_reconstruction(self):
        report = validate(self.data)
        self.assertEqual(report['literal_stripping_controls'], 2808)
        self.assertEqual(report['graphs']['broad']['cyclic_component_sizes'], [10])

    def test_missing_carry_zero_branch_is_rejected(self):
        graph = copy.deepcopy(self.data['broad'])
        graph['labelled_edges'] = [row for row in graph['labelled_edges'] if row[3][3] != 0]
        with self.assertRaises(AssertionError):
            verify_graph(graph, 'broad')

    def test_missing_broad_predecessor_is_rejected(self):
        graph = copy.deepcopy(self.data['broad'])
        graph['edges'].remove([[0, 4], [1, 20]])
        with self.assertRaises(AssertionError):
            verify_graph(graph, 'broad')

    def test_incorrect_dead_rank_is_rejected(self):
        graph = copy.deepcopy(self.data['narrow'])
        graph['finite_ranks'][0][1] += 1
        with self.assertRaises(AssertionError):
            verify_graph(graph, 'narrow')

    def test_witness_requires_literal_middle(self):
        witness = copy.deepcopy(self.data['nonstationary_second_pair_witness'])
        witness['states'][-1][0] += 1
        with self.assertRaises(AssertionError):
            verify_trajectory(witness, (267010, 5), 0, 22, 'narrow')

    def test_no_unconditional_stripping_domain_claim(self):
        altered = dict(self.data, stripping_global_domain_equality_asserted=True)
        with self.assertRaises(AssertionError):
            check_scope(altered)

    def test_no_broad_rigidity_or_infinite_orbit_claim(self):
        for name in ('broad_exterior_rigidity_asserted', 'finite_center_infinite_orbit_asserted',
                     'ordinary_lychrel_existence_asserted'):
            with self.subTest(name=name), self.assertRaises(AssertionError):
                check_scope(dict(self.data, **{name: True}))


if __name__ == '__main__':
    unittest.main()
