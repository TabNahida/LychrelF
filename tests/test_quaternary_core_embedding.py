"""Proof-contract corruption checks and retained-width boundary cases."""

from copy import deepcopy
import json
import unittest

from lychrelf.quaternary_core_embedding import (
    build_certificate, core_step, flank_graph, long_embedding, orbit_control,
    plateau_step, short_embedding, stationary_exit, stationary_wrapper,
)
from scripts.validate_quaternary_core_embedding import check_graph, validate


class QuaternaryCoreEmbeddingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = json.loads(json.dumps(build_certificate()))

    def test_independent_complete_graphs(self):
        result = validate(self.certificate, controls=False)
        self.assertEqual(result['short_graph']['states'], 15)
        self.assertEqual(result['long_graph']['edges'], 118)
        self.assertEqual(result['short_graph']['critical_off_loop_rank'], 5)

    def test_missing_and_duplicate_edges_rejected(self):
        for duplicate in (False, True):
            graph = deepcopy(self.certificate['short_graph'])
            if duplicate:
                graph['edges'].append(graph['edges'][0])
            else:
                graph['edges'].pop()
            with self.assertRaises(AssertionError):
                check_graph(graph, 'short')

    def test_wrong_center_carry_rejected(self):
        graph = deepcopy(self.certificate['long_graph'])
        graph['edges'][0][2]['epsilon'] ^= 1
        with self.assertRaises(AssertionError):
            check_graph(graph, 'long')

    def test_wrong_rank_rejected(self):
        graph = deepcopy(self.certificate['short_graph'])
        graph['off_loop_ranks'][0] += 1
        with self.assertRaises(AssertionError):
            check_graph(graph, 'short')

    def test_wrong_cycle_claim_rejected(self):
        graph = deepcopy(self.certificate['long_graph'])
        graph['self_loop_indices'] = []
        with self.assertRaises(AssertionError):
            check_graph(graph, 'long')

    def test_relaxed_graph_not_claimed_realizable(self):
        graph = deepcopy(self.certificate['short_graph'])
        graph['arbitrary_center_branch_choices_are_relaxed'] = False
        with self.assertRaises(AssertionError):
            check_graph(graph, 'short')

    def test_exact_lifetime_and_domain_contracts(self):
        for section, key, value in (
            ('lifetime_bounds', 'maximum_additional_plateau_maps', 4),
            ('lifetime_bounds', 'central_failure_additional_maps', 3),
            ('lifetime_bounds', 'initial_failure_T_zero_included', False),
            ('core_definition', 'normalization_performed', True),
            ('core_definition', 'output_width_increment', 2),
        ):
            certificate = deepcopy(self.certificate)
            certificate[section][key] = value
            with self.assertRaises(AssertionError):
                validate(certificate, controls=False)

    def test_unproved_scope_corruption_rejected(self):
        for field in ('ordinary_lychrel_existence_asserted',
                      'one_fixed_finite_seed_infinite_survival_asserted',
                      'universal_plateau_termination_asserted',
                      'uniform_C_wrapper_overhead_asserted',
                      'image_failure_residual_exactly_four_or_five_asserted'):
            certificate = deepcopy(self.certificate)
            certificate[field] = True
            with self.assertRaises(AssertionError):
                validate(certificate, controls=False)

    def test_empty_and_initial_failure_off_by_one(self):
        self.assertIsNone(plateau_step(0, 0))
        self.assertEqual(core_step(0, 0), (None, 'image'))
        self.assertEqual(core_step(0, 1), (None, 'central'))
        self.assertEqual(orbit_control(0, 0, short_embedding), (0, 'image', 4))
        self.assertEqual(orbit_control(0, 0, long_embedding), (0, 'image', 5))
        self.assertEqual(orbit_control(0, 1, short_embedding), (0, 'central', 2))
        self.assertEqual(orbit_control(7, 2, long_embedding), (0, 'image', 4))

    def test_stationary_exit_is_one_sided(self):
        self.assertIsNone(plateau_step(0, 0))
        self.assertEqual(plateau_step(*stationary_wrapper(0, 0)), stationary_exit(0, 0))
        with self.assertRaises(ValueError):
            stationary_exit(0, 1)

    def test_short_long_padding_and_retained_zeros(self):
        for value, width in ((0, 0), (0, 1), (1, 3), (7, 2)):
            padded = 3*4**(width+1)+4*value, width+2
            self.assertEqual(long_embedding(value, width), short_embedding(*padded))
        self.assertNotEqual(short_embedding(0, 0), short_embedding(0, 1))

    def test_invalid_word_inputs_rejected(self):
        for value, width in ((True, 1), (0, True), (-1, 2), (4, 1), (0, -1), (1.5, 2)):
            with self.assertRaises(ValueError):
                short_embedding(value, width)
        with self.assertRaises(ValueError):
            flank_graph(0, (0, 0), (0, 0))


if __name__ == '__main__':
    unittest.main()
