"""Reject missing overflow branches, incomplete terminal graphs, and scope overclaims."""
import copy
import gzip
import json
from pathlib import Path
import unittest
from lychrelf.senary_center_dynamics import terminal_graph
from scripts.validate_senary_center_dynamics import (
    PATTERNS, construct, literal_step, prefix, validate, verify_constants, verify_context_witness, verify_contract, verify_growth_search,
    verify_handoffs, verify_modular_filter, verify_profiles, verify_terminal_graph,
)
ROOT = Path(__file__).resolve().parents[1]


class SenaryCenterDynamicsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = json.loads(gzip.decompress(
            (ROOT/'results/senary_center_dynamics_certificate.json.gz').read_bytes()))

    def test_structural_certificate_and_preservation(self):
        result = validate(self.certificate, controls=False)
        self.assertEqual(result['status'], 'structural_checks_passed')
        self.assertEqual(result['preserved_non_overview_bindings'], 1068)
        self.assertFalse(result['imports_new_producer_arithmetic'])
        self.assertFalse(result['ordinary_lychrel_existence_asserted'])

    def test_altered_block_constant_is_rejected(self):
        rows = copy.deepcopy(self.certificate['block_constants'])
        rows[1]['alpha'] += 1
        with self.assertRaises(AssertionError):
            verify_constants(rows)

    def test_missing_overflow_profile_is_rejected(self):
        rows = copy.deepcopy(self.certificate['boundary_profiles'])
        rows[0]['profiles'].pop()
        with self.assertRaises(AssertionError):
            verify_profiles(rows)

    def test_altered_overflow_pair_sum_is_rejected(self):
        rows = copy.deepcopy(self.certificate['boundary_profiles'])
        row = next(row for row in rows[2]['profiles'] if row['state'][1] == 1)
        row['output'][-1] = 6
        with self.assertRaises(AssertionError):
            verify_profiles(rows)

    def test_missing_terminal_edge_is_rejected(self):
        graph = copy.deepcopy(self.certificate['terminal_prefix_graphs'][0])
        graph['edges'].pop()
        with self.assertRaises(AssertionError):
            verify_terminal_graph(graph, (3, 6, 5, 4))

    def test_understated_terminal_rank_is_rejected(self):
        graph = copy.deepcopy(self.certificate['terminal_prefix_graphs'][1])
        graph['ranks'][0] = 2
        with self.assertRaises(AssertionError):
            verify_terminal_graph(graph, (3, 6, 5, 2))

    def test_context_failure_cannot_be_claimed_closed(self):
        row = copy.deepcopy(self.certificate['context_failure_witness'])
        row['fixed_four_pair_context_closed'] = True
        with self.assertRaises(AssertionError):
            verify_context_witness(row)

    def test_even_center_modular_filter_overclaim_is_rejected(self):
        row = copy.deepcopy(self.certificate['modular_filter'])
        row['even_center_radial_mod7_filter_asserted'] = True
        with self.assertRaises(AssertionError):
            verify_modular_filter(row)

    def test_small_growth_replay_is_explicitly_partial(self):
        result = verify_growth_search(self.certificate['growth_search'], replay_max_width=4)
        self.assertEqual(result['replayed_inputs'], 615)
        self.assertEqual(result['unreplayed_larger_control_inputs'], 74052)
        self.assertFalse(result['all_declared_results_replayed'])

    def test_growth_survival_tampering_is_rejected(self):
        record = copy.deepcopy(self.certificate['growth_search'])
        record['rows'][0]['survive48'] = 0
        with self.assertRaises(AssertionError):
            verify_growth_search(record, replay_max_width=0)

    def test_growth_scope_overclaim_is_rejected(self):
        for key in ('larger_center_widths_excluded', 'other_return_durations_excluded'):
            with self.subTest(key=key):
                record = copy.deepcopy(self.certificate['growth_search'])
                record[key] = True
                with self.assertRaises(AssertionError):
                    verify_growth_search(record, replay_max_width=0)

    def test_handoffs_and_first_reinjection_examples(self):
        result = verify_handoffs(self.certificate['handoff_controls'])
        self.assertTrue(result['all_three_handoffs_replayed'])
        self.assertEqual(result['first_overflow_examples_replayed'], 3)

    def test_empty_center_uses_overflow_branch(self):
        for phase in range(3):
            value, width = literal_step(*construct(PATTERNS[phase], 0, 0))
            self.assertEqual(width, 49)
            self.assertEqual(prefix(value, width, 24), PATTERNS[(phase+1) % 3][:-1]+[7])
            self.assertEqual(value//6**24 % 6, 1)

    def test_state_cap_is_incomplete(self):
        graph = terminal_graph((3, 6, 5, 4), state_cap=1)
        self.assertEqual(graph['status'], 'state_cap_incomplete')
        self.assertFalse(graph['complete'])
        self.assertNotIn('maximum_successful_maps', graph)

    def test_infinite_seed_and_failed_abstraction_overclaims_are_rejected(self):
        for key in ('growth_cycle_found', 'canonical_family_termination_proved',
                    'one_fixed_finite_seed_infinite_survival_asserted',
                    'ordinary_lychrel_existence_asserted', 'failed_abstractions_used_as_proof'):
            with self.subTest(key=key):
                data = copy.deepcopy(self.certificate)
                data[key] = True
                with self.assertRaises(AssertionError):
                    verify_contract(data)


if __name__ == '__main__':
    unittest.main()
