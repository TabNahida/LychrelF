"""Reject incomplete entry proofs and check the full independent reconstruction."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from scripts.validate_base1535_growth import (
    check_scope, stationary_word, validate, verify_base, verify_entry_exclusions, verify_family,
)

ROOT = Path(__file__).resolve().parents[1]


class Base1535GrowthTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress((ROOT/'results/base1535_growth_certificate.json.gz').read_bytes()))
        cls.pattern = stationary_word()

    def test_independent_complete_basin_and_all_four_entry_languages(self):
        report = validate(self.data)
        self.assertEqual(report['proved_minimum_initial_width'], 720)
        self.assertEqual(report['base_result']['maximum_entry_delay'], 3)

    def test_missing_final_entry_horizon_rejected(self):
        with self.assertRaises(AssertionError):
            verify_entry_exclusions(self.data['entry_exclusions'][:-1], self.pattern)

    def test_empty_target_substitution_rejected(self):
        rows = copy.deepcopy(self.data['entry_exclusions'])
        rows[0]['roots'][0] = 0
        with self.assertRaises(AssertionError):
            verify_entry_exclusions(rows, self.pattern)

    def test_necessary_boundary_is_not_falsely_declared_empty(self):
        row = copy.deepcopy(self.data['base_result'])
        row['boundary'][0]['root'] = 0
        row['boundary'][0]['radial_source_count'] = 0
        with self.assertRaises(AssertionError):
            verify_base(row, {1535: self.pattern})

    def test_false_delay_two_rejected(self):
        row = copy.deepcopy(self.data['base_result'])
        row['maximum_entry_delay'] = 2
        with self.assertRaises(AssertionError):
            verify_base(row, {1535: self.pattern})

    def test_changed_unary_stack_is_rejected(self):
        row = copy.deepcopy(self.data['family'])
        row['unary_layers'][2]['states'].pop()
        with self.assertRaises(AssertionError):
            verify_family(row)

    def test_wrong_fixed_point_is_rejected(self):
        row = copy.deepcopy(self.data['family'])
        row['repeat_from'] = 2
        with self.assertRaises(AssertionError):
            verify_family(row)

    def test_sharp_width_and_unbounded_center_scope(self):
        report = verify_family(self.data['family'])
        self.assertEqual(report['unary_fixed_point_begins_at_pair_count'], 3)
        row = dict(self.data)
        row['minimum_width_realizing_first_S_entry_at_time_three'] = 721
        with self.assertRaises(AssertionError):
            check_scope(row)

    def test_unproved_global_claims_rejected(self):
        for key in ('arbitrary_Q_orbit_termination_asserted', 'ordinary_lychrel_existence_asserted',
                    'all_critical_odd_bases_without_base_bound_asserted'):
            data = dict(self.data)
            data[key] = True
            with self.assertRaises(AssertionError):
                check_scope(data)


if __name__ == '__main__':
    unittest.main()
