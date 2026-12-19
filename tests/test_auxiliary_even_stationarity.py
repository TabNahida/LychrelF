"""Boundary cases and rejection controls for the all-even auxiliary classification."""
import copy
import gzip
import json
from pathlib import Path
import unittest
from lychrelf.auxiliary_even_stationarity import classify, construct_ray, root_padding_constants
from scripts.validate_auxiliary_even_stationarity import (
    validate, verify_decision, verify_ray, verify_padding, reconstruct_graph,
    symbolic_coordinate_checks,
)

ROOT = Path(__file__).resolve().parents[1]


class AuxiliaryEvenStationarityTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress(
            (ROOT/'results/auxiliary_even_stationarity_certificate.json.gz').read_bytes()))

    def test_even_base_scope_is_enforced(self):
        for value in (0, 1, 3, -4, 4.0, True):
            with self.assertRaises(ValueError):
                classify(value)

    def test_base_two_uses_its_distinct_boundary_root(self):
        ray = construct_ray(2)
        self.assertEqual(ray['prefix'], [0])
        self.assertEqual(ray['period'], [1])
        verify_ray(json.loads(json.dumps(ray)), classify(2))

    def test_first_hit_order_matters(self):
        # Base six reaches an escape before the same orbit later reaches -3.
        self.assertEqual(classify(6)['doubling_orbit'], [10, 1])
        self.assertTrue(classify(6)['stationary_ray_exists'])
        self.assertEqual(classify(8)['doubling_orbit'], [10, 20])
        self.assertFalse(classify(8)['stationary_ray_exists'])
        with self.assertRaises(ValueError):
            construct_ray(8)

    def test_nonunit_progression_has_root_cycles(self):
        for base in (4, 14, 24, 34, 104, 1004):
            decision = classify(base)
            self.assertEqual(decision['outcome'], 'root_cycle')
            self.assertTrue(all(value % 5 == 0 for value in decision['doubling_orbit']))

    def test_base_four_single_pair_padding(self):
        row = root_padding_constants(4, [2])
        self.assertEqual([row[key] for key in ('U', 'V', 'D', 'J')], [2, 2, 1, 1])
        verify_padding(row)

    def test_independent_complete_census_and_symbolic_identities(self):
        result = validate(self.data, controls=False)
        self.assertEqual(result['complete_graphs'], 75)
        self.assertEqual(result['positive_rays'], 58)
        self.assertEqual(result['exact_root_paddings'], 32)
        self.assertEqual(symbolic_coordinate_checks()['unbounded_affine_identities_checked'], 5)

    def test_reversed_escape_and_obstruction_claim_rejected(self):
        row = copy.deepcopy(self.data['finite_census']['decisions'][2])
        row['outcome'] = 'obstruction'
        with self.assertRaises(AssertionError):
            verify_decision(row)

    def test_missing_carry_edge_rejected(self):
        graph = copy.deepcopy(self.data['finite_census']['complete_graphs'][0])
        graph['edges'].pop()
        with self.assertRaises(AssertionError):
            reconstruct_graph(graph)

    def test_corrupted_root_padding_constant_rejected(self):
        row = copy.deepcopy(self.data['finite_census']['paddings'][0])
        row['D'] += 1
        with self.assertRaises(AssertionError):
            verify_padding(row)

    def test_padding_does_not_claim_overflow_branch_or_domain_equivalence(self):
        for key in ('source_domain_equivalence_asserted', 'outer_overflow_branch_classified'):
            row = copy.deepcopy(self.data['finite_census']['paddings'][0])
            row[key] = True
            with self.assertRaises(AssertionError):
                verify_padding(row)

    def test_unproved_scope_flags_rejected(self):
        for key in ('critical_tail_rays_used_as_arbitrary_center_buffers',
                    'ordinary_lychrel_existence_asserted', 'finite_census_used_as_all_base_proof'):
            data = copy.deepcopy(self.data)
            data[key] = True
            with self.assertRaises(AssertionError):
                validate(data, controls=False, hashes=False)


if __name__ == '__main__':
    unittest.main()
