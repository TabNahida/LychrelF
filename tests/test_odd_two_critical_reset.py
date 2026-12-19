"""Checks for the enlarged unbounded critical-window certificate."""
from copy import deepcopy
from pathlib import Path
import gzip
import json
import unittest

from lychrelf.odd_two_critical_reset import local_case
from scripts.validate_odd_two_critical_reset import verify_case, verify_control, verify_scope

ROOT = Path(__file__).resolve().parents[1]


class TwoCriticalResetTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress((ROOT/'results/odd_two_critical_reset_certificate.json.gz').read_bytes()))

    def test_positive_two_row_case(self):
        verify_case(self.data['symbolic_cases'][0], 3, 2, 2)

    def test_positive_three_row_case(self):
        verify_case(self.data['symbolic_cases'][16], 3, 3, 1)

    def test_whole_root_control(self):
        verify_control(self.data['whole_root_controls'][0])

    def test_missing_carry_state_rejected(self):
        row = deepcopy(self.data['symbolic_cases'][0])
        row['layers'][0].pop()
        with self.assertRaises(AssertionError):
            verify_case(row, 3, 2, 2)

    def test_finite_parameter_cutoff_rejected(self):
        row = deepcopy(self.data['symbolic_cases'][0])
        row['parameter_domain'][1] = 1000000
        with self.assertRaises(AssertionError):
            verify_case(row, 3, 2, 2)

    def test_reference_formula_mutation_rejected(self):
        row = deepcopy(self.data['symbolic_cases'][0])
        row['reference_normalized'][-1][1] = 24
        with self.assertRaises(AssertionError):
            verify_case(row, 3, 2, 2)

    def test_unproved_scopes_rejected(self):
        for field in ('uniform_three_row_normalized_reset_asserted',
                      'uniform_fourth_entry_exclusion_asserted',
                      'all_width_growth_bound_asserted', 'ordinary_lychrel_existence_asserted'):
            data = deepcopy(self.data)
            data[field] = True
            with self.assertRaises(AssertionError):
                verify_scope(data)

    def test_remaining_interval_is_not_dropped(self):
        data = deepcopy(self.data)
        data['remaining_selection'] = []
        with self.assertRaises(AssertionError):
            verify_scope(data)

    def test_whole_layer_digest_mutation_rejected(self):
        control = deepcopy(self.data['whole_root_controls'][0])
        control['prefix_layers'][1]['sha256'] = '0'*64
        with self.assertRaises(AssertionError):
            verify_control(control)

    def test_parameter_and_depth_validation(self):
        for args in ((0, 2, 2), (3, 1, 2), (3, 3, 2)):
            with self.assertRaises(ValueError):
                local_case(*args)


if __name__ == '__main__':
    unittest.main()
