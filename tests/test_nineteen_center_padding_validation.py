"""Independent certificate rejection tests for exact base-nineteen center padding."""
import copy
import gzip
import json
from pathlib import Path
import unittest
from scripts.validate_nineteen_center_padding import (
    PADDING, construct, literal_p, literal_q, prefix, validate,
    verify_carry_tables, verify_contract, verify_eight_edges,
    verify_growth_search, verify_modular_filter, verify_q_constants,
    verify_recorded_complement_controls, verify_recorded_padding_controls,
)

ROOT = Path(__file__).resolve().parents[1]


class NineteenCenterPaddingValidationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = json.loads(gzip.decompress(
            (ROOT/'results/nineteen_center_padding_certificate.json.gz').read_bytes()))

    def test_independent_structural_replay_and_frozen_predecessor(self):
        result = validate(self.certificate, controls=False)
        self.assertEqual(result['status'], 'structural_checks_passed')
        self.assertEqual(result['preserved_non_overview_bindings'], 1105)
        self.assertFalse(result['imports_new_producer_arithmetic'])
        self.assertEqual(result['growth_search']['all_declared_edges_replayed'], 196)
        self.assertFalse(result['growth_search']['all_declared_inputs_replayed'])

    def test_modified_fixed_head_rejected(self):
        record = copy.deepcopy(self.certificate['carry_tables'])
        record['heads'][0]['alpha_head'][0] += 1
        with self.assertRaises(AssertionError):
            verify_carry_tables(record)

    def test_broken_repeating_carry_state_rejected(self):
        record = copy.deepcopy(self.certificate['carry_tables'])
        record['returning_block_computations']['U_tail']['carries'][-1] = 0
        with self.assertRaises(AssertionError):
            verify_carry_tables(record)

    def test_finite_samples_cannot_substitute_for_induction(self):
        record = copy.deepcopy(self.certificate['carry_tables'])
        record['finite_samples_used_as_all_k_proof'] = True
        with self.assertRaises(AssertionError):
            verify_carry_tables(record)

    def test_q_domain_failure_absorbed_by_outer_padding(self):
        self.assertIsNone(literal_q(18, 1))
        result = literal_q(*construct(PADDING, 18, 1))
        self.assertIsNotNone(result)
        self.assertEqual(prefix(*result, 3), [16, 23, 10])
        record = copy.deepcopy(self.certificate['q_block_constants'])
        record['padding_source_domain_equivalence'] = True
        with self.assertRaises(AssertionError):
            verify_q_constants(record)

    def test_empty_center_distinguishes_p_from_q(self):
        self.assertIsNone(literal_p(0, 0))
        self.assertEqual(literal_q(0, 0), (1, 1))
        result = literal_q(*construct(PADDING, 0, 0))
        self.assertEqual(prefix(*result, 3), PADDING)
        self.assertEqual(result[0]//19**3 % 19, 1)

    def test_corrupted_trajectory_step_rejected(self):
        rows = copy.deepcopy(self.certificate['eight_growth_edges'])
        rows[1]['Q_trajectory'][3][0] += 1
        with self.assertRaises(AssertionError):
            verify_eight_edges(rows)

    def test_omitted_growth_edge_rejected(self):
        record = copy.deepcopy(self.certificate['growth_search'])
        record['rows'][8]['edge_pairs'].pop()
        with self.assertRaises(AssertionError):
            verify_growth_search(record, cpp_replay=False)

    def test_six_map_search_does_not_exclude_longer_return(self):
        for key in ('larger_center_widths_excluded', 'other_return_durations_excluded',
                    'eighteen_map_three_block_returns_excluded'):
            with self.subTest(key=key):
                record = copy.deepcopy(self.certificate['growth_search'])
                record[key] = True
                with self.assertRaises(AssertionError):
                    verify_growth_search(record, cpp_replay=False)

    def test_modular_filter_cannot_be_transferred_to_even_width(self):
        record = copy.deepcopy(self.certificate['modular_filter'])
        record['even_width_radial_mod40_filter_asserted'] = True
        with self.assertRaises(AssertionError):
            verify_modular_filter(record)

    def test_wrong_affine_constant_rejected(self):
        record = copy.deepcopy(self.certificate['modular_filter'])
        record['odd_width_Q_six_steps_affine'][1] -= 1
        with self.assertRaises(AssertionError):
            verify_modular_filter(record)

    def test_padding_trace_tampering_rejected(self):
        record = copy.deepcopy(self.certificate['padding_controls'])
        record['trace_digest'] = '0'*64
        with self.assertRaises(AssertionError):
            verify_recorded_padding_controls(record)

    def test_conjugacy_domain_count_tampering_rejected(self):
        record = copy.deepcopy(self.certificate['complement_controls'])
        record['rows'][0]['inner_Q_defined'] = 0
        with self.assertRaises(AssertionError):
            verify_recorded_complement_controls(record)

    def test_unproved_infinite_seed_and_solver_exclusions_rejected(self):
        for key in ('growth_cycle_found', 'one_fixed_finite_seed_infinite_survival_asserted',
                    'ordinary_lychrel_existence_asserted', 'canonical_family_termination_proved',
                    'solver_unsat_used_as_mathematical_proof', 'unknown_used_as_exclusion'):
            with self.subTest(key=key):
                record = copy.deepcopy(self.certificate)
                record[key] = True
                with self.assertRaises(AssertionError):
                    verify_contract(record)


if __name__ == '__main__':
    unittest.main()
