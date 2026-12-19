"""Independent graph completeness and termination proof-contract controls."""

from copy import deepcopy
import json
import unittest

from lychrelf.quaternary_buffer_fronts import build_certificate, dag_ranks, seed_word
from scripts.validate_quaternary_buffer_fronts import (
    check_front, check_initialization, check_profiles, check_terminal, validate,
)


class QuaternaryBufferFrontTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = json.loads(json.dumps(build_certificate()))

    def test_complete_independent_graphs(self):
        result = validate(self.certificate, controls=False)
        self.assertEqual(result['front_graph']['states'], 199)
        self.assertEqual(result['terminal_graph']['maximum_successful_maps'], 1)

    def test_missing_front_edge_rejected(self):
        graph = deepcopy(self.certificate['front_graph'])
        graph['edges'].pop()
        with self.assertRaises(AssertionError):
            check_front(graph)

    def test_false_front_decrease_rejected(self):
        graph = deepcopy(self.certificate['front_graph'])
        graph['edges'][0][2] = 1-graph['edges'][0][2]
        with self.assertRaises(AssertionError):
            check_front(graph)

    def test_false_zero_decrease_rank_rejected(self):
        graph = deepcopy(self.certificate['front_graph'])
        graph['zero_decrease_ranks'][0] += 1
        with self.assertRaises(AssertionError):
            check_front(graph)

    def test_last_output_profile_corruption_rejected(self):
        profiles = deepcopy(self.certificate['boundary_profiles'])
        profiles[0]['state_and_last_output'][0][1] += 1
        with self.assertRaises(AssertionError):
            check_profiles(profiles)

    def test_terminal_actual_root_edge_required(self):
        graph = deepcopy(self.certificate['terminal_graph'])
        graph['edges'].pop()
        with self.assertRaises(AssertionError):
            check_terminal(graph, self.certificate['front_graph'])

    def test_initialization_finite_center_corruption_rejected(self):
        row = deepcopy(self.certificate['initialization'])
        row['trace'][20]['radial'][-1] += 1
        with self.assertRaises(AssertionError):
            check_initialization(row)

    def test_bound_and_scope_corruptions_rejected(self):
        for field in ('every_finite_quaternary_plateau_terminates_asserted',
                      'exact_lifetime_formula_asserted', 'ordinary_lychrel_existence_asserted'):
            certificate = deepcopy(self.certificate)
            certificate[field] = True
            with self.assertRaises(AssertionError):
                validate(certificate, controls=False)
        certificate = deepcopy(self.certificate)
        certificate['upper_bound']['width_minus_twice_prefix'] = 7
        with self.assertRaises(AssertionError):
            validate(certificate, controls=False)
        certificate = deepcopy(self.certificate)
        certificate['upper_bound']['further_maps_bound'] = '3*p'
        with self.assertRaises(AssertionError):
            validate(certificate, controls=False)

    def test_cycle_and_seed_contract(self):
        with self.assertRaises(ValueError):
            dag_ranks(2, [(0, 1), (1, 0)])
        for k in (0, -1, True, 1.5):
            with self.assertRaises(ValueError):
                seed_word(k)
        self.assertEqual(len(seed_word(7)), 43)


if __name__ == '__main__':
    unittest.main()
