"""Adversarial checks for the all-radius potential and its scope boundaries."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from scripts.validate_quaternary_temporal_potential import (
    validate, verify_claims, verify_controls, verify_delays, verify_local,
    verify_ranks, verify_symbolic,
)

ROOT = Path(__file__).resolve().parents[1]


class QuaternaryTemporalPotentialTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress((ROOT/'results/quaternary_temporal_potential_certificate.json.gz').read_bytes()))

    def test_complete_independent_validation(self):
        result = validate(self.data)
        self.assertEqual(result['finite_prefix_edges'], 23811)
        self.assertTrue(result['short_width_and_final_state_allowances_verified'])

    def test_missing_carry_edge_and_wrong_inward_class_rejected(self):
        changed = copy.deepcopy(self.data)
        changed['local_classes'][0]['complete_edges'].pop()
        with self.assertRaises(AssertionError):
            verify_local(changed)
        changed = copy.deepcopy(self.data)
        changed['loop_class_transitions'][-1][-1] = 'F'
        with self.assertRaises(AssertionError):
            verify_local(changed)

    def test_wrong_symbolic_envelope_rejected(self):
        changed = copy.deepcopy(self.data)
        changed['symbolic_weighted_path_envelopes']['frontiers']['F'][0][1] = 0
        with self.assertRaises(AssertionError):
            verify_symbolic(changed, verify_local(self.data))

    def test_wrong_potential_offset_and_recurrence_rejected(self):
        relations = verify_local(self.data)
        changed = copy.deepcopy(self.data)
        changed['weighted_rank_tables'][3]['classes']['R']['offsets'][0] += 1
        with self.assertRaises(AssertionError):
            verify_ranks(changed, relations)
        changed = copy.deepcopy(self.data)
        changed['root_bound_recurrence']['recurrence_start'] = 3
        with self.assertRaises(AssertionError):
            verify_ranks(changed, relations)

    def test_corrupt_prefix_potentials_rejected(self):
        changed = copy.deepcopy(self.data)
        changed['finite_prefix_controls'][1]['potentials_digest'] = '0'*64
        with self.assertRaises(AssertionError):
            verify_controls(changed)

    def test_short_width_and_last_source_allowances_are_required(self):
        for key, value in (('short_width_allowance', '0'),
                           ('terminal_state_additional_allowance', 0),
                           ('source_map_must_be_defined', False),
                           ('selected_times_required_distinct', False)):
            changed = copy.deepcopy(self.data)
            changed['observation_bound'][key] = value
            with self.assertRaises(AssertionError):
                verify_claims(changed)

    def test_corrupt_delayed_change_example_rejected(self):
        changed = copy.deepcopy(self.data['delayed_change_controls'])
        changed[-1]['outer_symbol_changes'][0][0] -= 1
        with self.assertRaises(AssertionError):
            verify_delays(changed)

    def test_unsupported_stronger_claims_rejected(self):
        for key in ('uniform_stabilization_time_asserted', 'all_unbounded_head_embeddings_excluded',
                    'infinite_finite_P_seed_existence_asserted',
                    'ordinary_lychrel_existence_or_nonexistence_asserted',
                    'finite_controls_used_as_unbounded_proof'):
            changed = copy.deepcopy(self.data)
            changed[key] = True
            with self.assertRaises(AssertionError):
                verify_claims(changed)


if __name__ == '__main__':
    unittest.main()
