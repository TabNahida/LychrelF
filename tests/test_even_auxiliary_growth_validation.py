"""Corruption controls for the independent even Q/F growth evidence checker."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from scripts.validate_even_auxiliary_growth import (
    read_frozen_rays, verify_root_padding, verify_root_controls,
    verify_critical_head, verify_critical_controls, verify_counterexample,
    verify_growth, verify_graph_summary, verify_lifetimes, verify_failure,
    verify_stationary_mismatches, check_scope, apply_f, wrap, radial,
)

ROOT = Path(__file__).resolve().parents[1]


class EvenAuxiliaryGrowthValidationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress(
            (ROOT/'results/even_auxiliary_growth_certificate.json.gz').read_bytes()))
        cls.rays = read_frozen_rays()

    def test_all_root_constants_rebuilt_from_frozen_carry_witnesses(self):
        for row in self.data['root_two_branch_constants']:
            verify_root_padding(row, self.rays[row['base']])

    def test_altered_root_block_constant_is_rejected(self):
        row = copy.deepcopy(self.data['root_two_branch_constants'][0])
        row['D'] += 1
        with self.assertRaises(AssertionError):
            verify_root_padding(row, self.rays[row['base']])

    def test_root_padding_domain_equivalence_is_rejected(self):
        row = copy.deepcopy(self.data['root_two_branch_constants'][0])
        row['source_domain_equivalence_asserted'] = True
        with self.assertRaises(AssertionError):
            verify_root_padding(row, self.rays[row['base']])

    def test_incorrect_padding_branch_counts_are_rejected(self):
        roots = self.data['root_two_branch_constants'][:1]
        row = copy.deepcopy(self.data['root_two_branch_controls'])
        row['rows'] = row['rows'][:1]
        row['total'] = row['rows'][0]['controls']
        row['rows'][0]['overflow'] += 1
        with self.assertRaises(AssertionError):
            verify_root_controls(row, roots)

    def test_all_critical_head_constants_rebuilt(self):
        for row in self.data['critical_head_constants']:
            verify_critical_head(row, self.rays[row['base']])

    def test_wrong_critical_boundary_state_is_rejected(self):
        row = copy.deepcopy(self.data['critical_head_constants'][0])
        row['required_terminal_state'][1] = 0
        with self.assertRaises(AssertionError):
            verify_critical_head(row, self.rays[row['base']])

    def test_critical_domain_failures_are_checked(self):
        row = dict(self.data['critical_controls'])
        row['F_domain_failures_equivalent_under_padding'] += 1
        with self.assertRaises(AssertionError):
            verify_critical_controls(row, self.data['critical_head_constants'])

    def test_F_padding_includes_base_two_and_empty_center_boundaries(self):
        for base in (2, 6):
            for width in range(2):
                for value in range(base**width):
                    inner = apply_f(value, width, base)
                    outer = apply_f(*wrap([base-1], value, width, base), base)
                    self.assertEqual(inner is None, outer is None)
                    if inner is not None:
                        self.assertEqual(radial(*outer, 1, base), [base-1])
                        self.assertEqual(outer[0]//base % base**inner[1], inner[0])

    def test_base34_counterexample_is_literal(self):
        verify_counterexample(self.data['nineteen_obstruction_counterexample'], self.rays[34])

    def test_corrupted_counterexample_integer_is_rejected(self):
        row = copy.deepcopy(self.data['nineteen_obstruction_counterexample'])
        row['first_Q'][0] += 1
        with self.assertRaises(AssertionError):
            verify_counterexample(row, self.rays[34])

    def test_incorrect_finite_growth_target_is_rejected(self):
        rows = copy.deepcopy(self.data['census_inputs']['Q_growth'][:4])
        report = copy.deepcopy(self.data['Q_growth_graphs'])
        report['rows'] = report['rows'][:4]
        report['inputs'] = sum(row['centers'] for row in rows)
        self.assertEqual(rows[-1]['width'], 3)
        rows[-1]['returns'][0]['edges'][0][1] += 1
        with self.assertRaises(AssertionError):
            verify_growth(rows, report, {4: [2]}, {4: 3}, 'Q')

    def test_wrong_weighted_path_bound_is_rejected(self):
        summary = {'cycle_detected': False, 'cycle_witness_nodes': [], 'maximum_path_block_weight': 2}
        with self.assertRaises(AssertionError):
            verify_graph_summary({0: [(1, 2)], 1: [(2, 3)]}, summary)

    def test_noncyclic_witness_node_is_rejected(self):
        summary = {'cycle_detected': True, 'cycle_witness_nodes': [1], 'maximum_path_block_weight': None}
        with self.assertRaises(AssertionError):
            verify_graph_summary({0: [(0, 1), (1, 1)]}, summary)

    def test_lifetime_cap_count_corruption_is_rejected(self):
        rows = copy.deepcopy(self.data['census_inputs']['lifetimes'])
        rows[0]['capped'] = 1
        with self.assertRaises(AssertionError):
            verify_lifetimes(rows)

    def test_stopping_time_corruption_is_rejected(self):
        row = dict(self.data['continued_failure_witnesses'][0])
        row['successful_maps'] -= 1
        with self.assertRaises(AssertionError):
            verify_failure(row, (122, 23, 2, 1236))

    def test_base140_failure_is_independently_replayed(self):
        row = self.data['continued_failure_witnesses'][1]
        self.assertEqual(verify_failure(row, (140, 2250, 3, 1265)), 1265)

    def test_base_four_stationary_exception_cannot_be_removed(self):
        rows = copy.deepcopy(self.data['stationary_central_mismatches'])
        rows[0]['fully_stationary_orbit_obstructed'] = True
        with self.assertRaises(AssertionError):
            verify_stationary_mismatches(rows, self.data['root_two_branch_constants'])

    def test_unproved_infinite_or_unbounded_scope_claims_are_rejected(self):
        for key in ('new_infinite_Q_seed_outside_base_four_proved',
                    'arbitrary_Q_orbit_termination_asserted',
                    'all_S_growth_cycles_outside_base_four_excluded',
                    'cap_survivors_asserted_infinite', 'ordinary_lychrel_existence_asserted',
                    'second_independent_census_of_nonedges', 'finite_search_used_as_unbounded_proof'):
            data = dict(self.data)
            data[key] = True
            with self.assertRaises(AssertionError):
                check_scope(data)


if __name__ == '__main__':
    unittest.main()
