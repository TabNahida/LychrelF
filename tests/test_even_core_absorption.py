"""Finite-language evidence, symbolic carry completeness, and scope contracts."""
import copy
import gzip
import json
from pathlib import Path
import unittest
from scripts.validate_even_core_absorption import (
    validate, verify_carry_table, verify_contract, verify_controls,
    verify_exact_two_guard_batches, verify_quaternary_obstruction,
)

ROOT = Path(__file__).resolve().parents[1]


class EvenCoreAbsorptionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = json.loads(gzip.decompress(
            (ROOT/'results/even_core_absorption_certificate.json.gz').read_bytes()))

    def test_complete_independent_proof(self):
        result = validate(self.certificate)
        self.assertEqual(result['status'], 'passed')
        self.assertEqual(result['preserved_non_overview_bindings'], 1019)
        self.assertTrue(result['quaternary_normalized_core_cycles_excluded'])
        self.assertFalse(result['quaternary_all_width_termination_asserted'])

    def test_missing_even_carry_branch_is_rejected(self):
        certificate = copy.deepcopy(self.certificate)
        certificate['even_guard_carry_transitions'].pop(2)
        with self.assertRaises(AssertionError):
            verify_carry_table(certificate)

    def test_removed_or_broadened_source_digit_scope_is_rejected(self):
        for scope in (None, 'any', '0 or b/2'):
            with self.subTest(scope=scope):
                certificate = copy.deepcopy(self.certificate)
                if scope is None:
                    del certificate['exact_two_guard_obstruction_source_last_digit']
                else:
                    certificate['exact_two_guard_obstruction_source_last_digit'] = scope
                with self.assertRaises(AssertionError):
                    verify_contract(certificate)

    def test_corrupted_symbolic_pair_sum_is_rejected(self):
        certificate = copy.deepcopy(self.certificate)
        certificate['even_guard_carry_transitions'][0]['pair_sum_in_q'][1] = 0
        with self.assertRaises(AssertionError):
            verify_carry_table(certificate)

    def test_wrong_first_source_digit_is_rejected(self):
        proof = copy.deepcopy(self.certificate['quaternary_obstruction'])
        proof['stages'][0]['upper_inverse']['first_symbol'] = 2
        with self.assertRaises(AssertionError):
            verify_quaternary_obstruction(proof)

    def test_false_empty_inverse_acceptance_is_rejected(self):
        proof = copy.deepcopy(self.certificate['quaternary_obstruction'])
        proof['overflowing_image_inverse']['automaton']['accepting'] = [0]
        with self.assertRaises(AssertionError):
            verify_quaternary_obstruction(proof)

    def test_removed_finite_center_acceptance_is_rejected(self):
        proof = copy.deepcopy(self.certificate['quaternary_obstruction'])
        stage = proof['stages'][0]['lower_inverse']['automaton']
        stage['accepting'] = []
        with self.assertRaises(AssertionError):
            verify_quaternary_obstruction(proof)

    def test_wrong_exact_guard_target_is_rejected(self):
        proof = copy.deepcopy(self.certificate['two_guard_batches'])
        proof[0]['target']['rows'][0][3] = -1
        with self.assertRaises(AssertionError):
            verify_exact_two_guard_batches(proof)

    def test_two_guard_overclaim_on_actual_image_is_rejected(self):
        rows = copy.deepcopy(self.certificate['finite_controls'])
        rows[0]['normalized_orbit'][-1][-1] = 2
        with self.assertRaises(AssertionError):
            verify_controls(rows)

    def test_all_width_termination_or_ordinary_lychrel_claim_is_rejected(self):
        for key in ('quaternary_all_width_termination_asserted',
                    'quaternary_infinite_core_orbit_asserted', 'ordinary_lychrel_existence_asserted'):
            with self.subTest(key=key):
                data = copy.deepcopy(self.certificate)
                data[key] = True
                with self.assertRaises(AssertionError):
                    verify_contract(data)


if __name__ == '__main__':
    unittest.main()
