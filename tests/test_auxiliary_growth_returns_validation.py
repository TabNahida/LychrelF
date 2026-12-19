"""Guard the all-width growth obstruction against missing boundaries and scope inflation."""
import copy
import gzip
import json
from pathlib import Path
import unittest
from scripts.validate_auxiliary_growth_returns import (
    validate, verify_preimages, verify_constants, verify_examples,
)

ROOT = Path(__file__).resolve().parents[1]


class AuxiliaryGrowthValidationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress(
            (ROOT/'results/auxiliary_growth_returns_certificate.json.gz').read_bytes()))

    def test_independent_all_width_proof_tables(self):
        result = validate(self.data, controls=False)
        self.assertTrue(result['all_finite_width_S_growth_cycles_excluded'])
        self.assertEqual(result['preimages']['unbounded_source_width_necessary_paths'], 16)
        self.assertFalse(result['arbitrary_Q_orbit_termination_asserted'])

    def test_missing_preimage_path_rejected(self):
        record = copy.deepcopy(self.data['preimage_proof'])
        record['source_width_at_least_six'][5]['paths'].pop()
        with self.assertRaises(AssertionError):
            verify_preimages(record)

    def test_five_digit_center_boundary_is_required(self):
        record = copy.deepcopy(self.data['preimage_proof'])
        record['source_width_five_central_closure'][0]['closures'].pop()
        with self.assertRaises(AssertionError):
            verify_preimages(record)

    def test_unclosed_carry_paths_are_only_necessary(self):
        record = copy.deepcopy(self.data['preimage_proof'])
        record['unclosed_paths_used_as_sufficiency'] = True
        with self.assertRaises(AssertionError):
            verify_preimages(record)

    def test_shifted_branch_constant_is_not_optional(self):
        record = copy.deepcopy(self.data['block_constants'])
        record[0]['high_remainder'] = 0
        with self.assertRaises(AssertionError):
            verify_constants(record)

    def test_longer_edges_exist_and_factor_literally(self):
        result = verify_examples(self.data['longer_return_examples'])
        self.assertEqual(result['literal_six_map_factors_checked'], 5)
        rows = copy.deepcopy(self.data['longer_return_examples'])
        rows[1]['six_map_factorization'][1]['residual_value'] += 1
        with self.assertRaises(AssertionError):
            verify_examples(rows)

    def test_no_general_Q_orbit_exclusion_is_claimed(self):
        for key in ('arbitrary_Q_orbit_termination_asserted', 'other_growth_structures_excluded',
                    'ordinary_lychrel_existence_asserted', 'finite_search_used_as_unbounded_proof',
                    'independent_second_census_of_all_nonedges'):
            data = copy.deepcopy(self.data)
            data[key] = True
            with self.assertRaises(AssertionError):
                validate(data, controls=False, hashes=False)


if __name__ == '__main__':
    unittest.main()
