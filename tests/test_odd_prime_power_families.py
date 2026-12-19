"""Reject false order, critical-phase, valuation, and scope certificates."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from lychrelf.odd_prime_power_families import family_member, lift_log, valuation_class
from scripts.validate_odd_prime_power_families import check_member, check_valuation, exact_order, scope

ROOT = Path(__file__).resolve().parents[1]


class PrimePowerFamiliesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((ROOT/'results/odd_prime_power_families_certificate.json').read_text())

    def test_positive_arithmetic_controls(self):
        for k in (1, 4, 5):
            check_member(family_member(k), k)
        for nu in (1, 2, 3, 32, 256):
            check_valuation(valuation_class(nu), nu)

    def test_A_need_not_be_first(self):
        member = family_member(4)
        self.assertLess(member['critical_D_phase'], member['critical_A_phase'])

    def test_multiple_of_true_order_is_rejected(self):
        with self.assertRaises(AssertionError):
            exact_order(-2, 137, 136, (2, 17))

    def test_wrong_prime_power_log_rejected(self):
        row = deepcopy(self.data['members'][1])
        row['local_logs'][1]['steps'][0]['digit'] ^= 1
        with self.assertRaises(AssertionError):
            check_member(row, 2)

    def test_swapped_critical_labels_rejected(self):
        row = deepcopy(self.data['members'][0])
        row['critical_A_phase'], row['critical_D_phase'] = row['critical_D_phase'], row['critical_A_phase']
        with self.assertRaises(AssertionError):
            check_member(row, 1)

    def test_higher_valuation_lift_rejected(self):
        row = deepcopy(self.data['valuation_classes'][2])
        row['exponent_residue'] = (row['exponent_residue']+4) % 8
        with self.assertRaises(AssertionError):
            check_valuation(row, 3)

    def test_minimum_width_parity_rejected(self):
        row = deepcopy(self.data['members'][0])
        row['minimum_width_2L_count'] += 1
        with self.assertRaises(AssertionError):
            check_member(row, 1)

    def test_unproved_extensions_rejected(self):
        for field in ('uniform_third_row_reset_asserted', 'uniform_first_entry_upper_bound_asserted',
                      'infinite_finite_center_orbit_asserted', 'ordinary_lychrel_existence_asserted',
                      'large_root_words_materialized'):
            data = deepcopy(self.data)
            data[field] = True
            with self.assertRaises(AssertionError):
                scope(data)

    def test_input_boundaries(self):
        for value in (0, -1, True, 1.0):
            with self.assertRaises(ValueError):
                family_member(value)
            with self.assertRaises(ValueError):
                valuation_class(value)
        with self.assertRaises(ValueError):
            lift_log(17, 8, 4, 1)


if __name__ == '__main__':
    unittest.main()
