"""Reject malformed carries, incomplete boundary proofs, and false scope claims."""
import copy
import gzip
import json
from pathlib import Path
import unittest
from scripts.validate_odd_core_descent import validate, verify_plateau, verify_guards, EXPECTED_BATCHES
ROOT = Path(__file__).resolve().parents[1]

class OddCoreDescentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress((ROOT/'results/odd_core_descent_certificate.json.gz').read_bytes()))

    def test_complete_independent_replay(self):
        report = validate(self.data)
        self.assertEqual(report['all_width_core_termination_bases'], [3, 5])
        self.assertEqual(report['preserved_non_overview_bindings'], 1003)

    def test_omitted_boundary_edge_rejected(self):
        batch = copy.deepcopy(self.data['plateau_batches'][0])
        batch['layers'][2]['edges'].pop()
        with self.assertRaises(AssertionError):
            verify_plateau(batch)

    def test_insufficient_width_rejected(self):
        batch = copy.deepcopy(self.data['plateau_batches'][1])
        batch['wide_image_minimum_width'] -= 1
        with self.assertRaises(AssertionError):
            verify_plateau(batch)

    def test_changed_center_rejected(self):
        batch = copy.deepcopy(self.data['guard_batches'][0])
        batch['stages'][0]['lower_inverse']['automaton']['accepting'] = []
        with self.assertRaises(AssertionError):
            verify_guards(batch, EXPECTED_BATCHES[0])

    def test_changed_source_digit_rejected(self):
        batch = copy.deepcopy(self.data['guard_batches'][4])
        batch['stages'][0]['upper_inverse']['first_symbol'] += 1
        with self.assertRaises(AssertionError):
            verify_guards(batch, EXPECTED_BATCHES[4])

    def test_guard_count_cannot_be_increased(self):
        batch = copy.deepcopy(self.data['guard_batches'][2])
        batch['guards'] += 1
        with self.assertRaises(AssertionError):
            verify_guards(batch, EXPECTED_BATCHES[2])

    def test_stronger_lifetime_constant_rejected(self):
        data = copy.deepcopy(self.data)
        data['successful_step_bounds']['5'] = '12*(initial_width+1)'
        with self.assertRaises(AssertionError):
            validate(data, check_hashes=False)

    def test_ordinary_termination_claim_rejected(self):
        data = copy.deepcopy(self.data)
        data['ordinary_reverse_add_termination_asserted'] = True
        with self.assertRaises(AssertionError):
            validate(data, check_hashes=False)

if __name__ == '__main__':
    unittest.main()
