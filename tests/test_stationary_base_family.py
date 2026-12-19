"""Mutations and exact finite controls for the unbounded stationary family."""
from copy import deepcopy
import unittest
from lychrelf.stationary_base_family import build_certificate, instance
from scripts.validate_stationary_base_family import check_symbolic, check_instance, normalized, validate


class StationaryBaseFamilyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = normalized(build_certificate())

    def test_independent_symbolic_and_finite_proofs(self):
        result = validate(self.certificate, controls=True)
        self.assertEqual(result['symbolic_verification']['unbounded_parameter_cells'], 21)
        self.assertEqual(result['symbolic_verification']['rational_combinations_checked'], 207)
        self.assertFalse(result['symbolic_verification']['finite_parameter_cutoff_used'])
        self.assertEqual(len(result['finite_instances']), 21)

    def test_wrong_affine_coefficient_rejected(self):
        data = deepcopy(self.certificate)
        data['symbolic_rows'][0]['next_x'][0] += 1
        with self.assertRaises(AssertionError):
            check_symbolic(data)

    def test_missing_unbounded_cell_rejected(self):
        data = deepcopy(self.certificate)
        data['symbolic_cells'].pop()
        with self.assertRaises(AssertionError):
            check_symbolic(data)

    def test_wrong_rational_witness_rejected(self):
        data = deepcopy(self.certificate)
        cell = next(c for c in data['symbolic_cells'] if 'infeasible_witness' in c)
        cell['infeasible_witness'][0][1] += 1
        with self.assertRaises(AssertionError):
            check_symbolic(data)

    def test_missing_digit_bound_rejected(self):
        data = deepcopy(self.certificate)
        cell = next(c for c in data['symbolic_cells'] if 'goals_nonnegative' in c)
        del cell['goals_nonnegative']['fhigh_below_base']
        with self.assertRaises(AssertionError):
            check_symbolic(data)

    def test_wrong_root_return_rejected(self):
        graph = deepcopy(self.certificate['finite_instances'][0])
        graph['edges'][graph['root']][1] = graph['root']
        with self.assertRaises(AssertionError):
            check_instance(graph)

    def test_wrong_order_modulus_rejected(self):
        graph = deepcopy(self.certificate['finite_instances'][2])
        graph['order_modulus'] *= 3
        with self.assertRaises(AssertionError):
            check_instance(graph)

    def test_missing_incorrect_phase_edge_rejected(self):
        graph = deepcopy(self.certificate['finite_instances'][0])
        buffer = graph['buffer_graph']
        del buffer['edges'][buffer['incorrect_output_edges'][0]]
        with self.assertRaises(AssertionError):
            check_instance(graph)

    def test_false_scope_extensions_rejected(self):
        for key in ('complete_base_classification_asserted', 'shortest_unrestricted_root_return_asserted',
                    'one_fixed_finite_seed_infinite_survival_asserted', 'ordinary_lychrel_existence_asserted'):
            data = deepcopy(self.certificate)
            data[key] = True
            with self.assertRaises(AssertionError):
                validate(data, controls=False)

    def test_zero_loss_claim_rejected(self):
        data = deepcopy(self.certificate)
        data['prefix_pairs_lost_per_map'] = 0
        with self.assertRaises(AssertionError):
            validate(data, controls=False)

    def test_large_base_order_and_phase_controls(self):
        for base in (130, 196, 604):
            result = check_instance(normalized(instance(base)))
            self.assertEqual(result['pattern_period'], result['multiplicative_order']-1)

    def test_base_contract(self):
        for base in (True, 2, 6, 12, 18, 4.0):
            with self.assertRaises(ValueError):
                instance(base)


if __name__ == '__main__':
    unittest.main()
