"""Complete layer reconstruction, actual digit replay, and scope corruptions."""
from copy import deepcopy
from pathlib import Path
import gzip
import json
import unittest

from scripts.validate_odd_higher_valuation_entries import (
    check_scope, independent_root, verify_data, verify_product, verify_witness,
)

ROOT = Path(__file__).resolve().parents[1]


class OddHigherValuationEntriesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress((ROOT/'results/odd_higher_valuation_entries_certificate.json.gz').read_bytes()))
        cls.refs, cls.stationary = independent_root(3507)

    def test_complete_independent_layer_and_literal_verification(self):
        result = verify_data(self.data)
        self.assertEqual(result['complete_product_state_occurrences'], 352676)
        self.assertEqual(result['complete_product_layers_compared'], 2065)
        self.assertEqual(result['literal_maps'], 4)
        self.assertTrue(result['all_saved_reachable_layers_compared'])

    def test_scope_rejects_uniform_short_width_and_unconditional_claims(self):
        for field in ('uniform_nu_three_bound_asserted', 'short_width_entry_bound_asserted',
                      'all_trajectories_enter_S_asserted', 'global_minimum_witness_width_asserted',
                      'arbitrary_Q_termination_asserted', 'ordinary_lychrel_existence_asserted'):
            data = dict(self.data)
            data[field] = True
            with self.assertRaises(AssertionError):
                check_scope(data)
        for field, value in (('base',3508), ('initial_width_scope','all widths'),
                             ('entry_time_bound_conditional_on_entry',3), ('critical_count',True)):
            data = dict(self.data)
            data[field] = value
            with self.assertRaises(AssertionError):
                check_scope(data)

    def test_missing_duplicate_or_wrong_layer_state_is_rejected(self):
        for mutation in ('missing', 'duplicate', 'pending'):
            case = deepcopy(self.data['empty_products'][0])
            if mutation == 'missing':
                case['layers'][3].pop()
            elif mutation == 'duplicate':
                case['layers'][3].append(case['layers'][3][0])
            else:
                stack = case['stack_rows'][case['layers'][3][0]]
                case['row_states'][stack[0]][4] += 1
            with self.assertRaises(AssertionError):
                verify_product(case, self.stationary, self.refs, 2, 2, 686)

    def test_wrong_pulse_and_premature_extinction_are_rejected(self):
        for mutation in ('word', 'cutoff', 'empty'):
            case = deepcopy(self.data['empty_products'][0])
            if mutation == 'word':
                case['required_output_word'][680] += 1
            elif mutation == 'cutoff':
                case['first_empty_phase'] -= 1
            else:
                case['layers'][3] = []
                case['layer_counts'][3] = 0
            with self.assertRaises(AssertionError):
                verify_product(case, self.stationary, self.refs, 2, 2, 686)

    def test_unused_archive_rows_and_duplicate_stack_are_rejected(self):
        for mutation in ('row', 'stack'):
            case = deepcopy(self.data['empty_products'][0])
            if mutation == 'row':
                case['row_states'].append([0,0,0,0,3506])
            else:
                case['stack_rows'].append(case['stack_rows'][0])
            with self.assertRaises(AssertionError):
                verify_product(case, self.stationary, self.refs, 2, 2, 686)

    def test_missing_obstruction_and_wrong_stationary_root_are_rejected(self):
        for mutation in ('product', 'root'):
            data = dict(self.data)
            if mutation == 'product':
                data['empty_products'] = self.data['empty_products'][:-1]
            else:
                data['stationary_states'] = deepcopy(self.data['stationary_states'])
                data['stationary_states'][0][4] += 1
            with self.assertRaises(AssertionError):
                verify_data(data)

    def test_literal_digit_carry_and_center_corruptions_are_rejected(self):
        for mutation in ('digit', 'carry', 'center', 'flags'):
            witness = deepcopy(self.data['literal_witness'])
            if mutation == 'digit':
                witness['literal_digit_stages'][2][300] ^= 1
            elif mutation == 'carry':
                witness['carry_paths'][0][681][1] ^= 1
            elif mutation == 'center':
                witness['center_stages'][0][0] += 1
            else:
                witness['prefix_flags'][3] = True
            with self.assertRaises(AssertionError):
                verify_witness(witness, self.stationary, self.refs)

    def test_witness_construction_is_reproducible(self):
        from lychrelf.auxiliary_stationary_rays import root_cycle
        from lychrelf.odd_higher_valuation_entries import fourth_entry
        actual = json.loads(json.dumps(fourth_entry(root_cycle(3507))))
        self.assertEqual(actual, self.data['literal_witness'])

    def test_certificate_and_report_share_the_same_scope(self):
        report = json.loads((ROOT/'results/odd_higher_valuation_entries_validation.json').read_text())
        self.assertEqual(check_scope(report), check_scope(self.data))


if __name__ == '__main__':
    unittest.main()
