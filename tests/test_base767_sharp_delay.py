"""Adversarial checks for the all-length delayed-entry family."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from scripts.validate_base767_sharp_delay import check_scope, validate, verify_family, verify_minimal_width

ROOT = Path(__file__).resolve().parents[1]


class Base767SharpDelayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress((ROOT/'results/base767_sharp_delay_certificate.json.gz').read_bytes()))

    def test_complete_independent_validation(self):
        self.assertEqual(validate(self.data)['minimum_width_realizing_first_S_entry_at_time_three'],133)

    def test_false_unary_fixed_point_rejected(self):
        row = copy.deepcopy(self.data['family'])
        row['unary_layers'][-1]['states'].pop()
        with self.assertRaises(AssertionError):
            verify_family(row)

    def test_empty_even_center_is_rejected(self):
        row = copy.deepcopy(self.data['family'])
        row['unary_layers'][0]['even_acceptance'] = True
        with self.assertRaises(AssertionError):
            verify_family(row)

    def test_omitted_earlier_entry_flag_rejected(self):
        row = copy.deepcopy(self.data['family'])
        row['prefix_layers'][-1][0][1] = 1
        with self.assertRaises(AssertionError):
            verify_family(row)

    def test_incomplete_minimal_width_proof_rejected(self):
        row = copy.deepcopy(self.data['width132_exclusion'])
        row['horizons'].pop()
        with self.assertRaises(AssertionError):
            verify_minimal_width(row,self.data['family']['stationary_pattern'])

    def test_finite_delay_is_not_infinite_survival(self):
        for flag in ('infinite_Q_survival_asserted','ordinary_lychrel_existence_asserted'):
            data = dict(self.data)
            data[flag] = True
            with self.assertRaises(AssertionError):
                check_scope(data)


if __name__ == '__main__':
    unittest.main()
