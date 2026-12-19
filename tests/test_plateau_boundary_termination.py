"""Adversarial certificate checks for uniform nonbinary plateau bounds."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.plateau_boundary_termination import build_batch
from scripts.validate_plateau_boundary_termination import validate, verify_batch

ROOT = Path(__file__).resolve().parents[1]


class PlateauBoundaryTerminationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress((ROOT/'results/plateau_boundary_termination_certificate.json.gz').read_bytes()))

    def test_independent_complete_replay(self):
        result = validate(self.data)
        self.assertEqual(result['preserved_non_overview_bindings'], 968)
        self.assertEqual([row.get('all_width_step_bound') for row in result['batches']],
                         [17, None, 14, None, None, None, None, None, None])

    def test_missing_edge_rejected(self):
        batch = copy.deepcopy(self.data['batches'][0])
        batch['layers'][0]['edges'].pop()
        with self.assertRaises(AssertionError):
            verify_batch(batch, check_short=False)

    def test_altered_image_prefix_candidate_rejected(self):
        batch = copy.deepcopy(self.data['batches'][0])
        batch['layers'][0]['states'][0] = [2, 2]
        with self.assertRaises(AssertionError):
            verify_batch(batch, check_short=False)

    def test_understated_bound_rejected(self):
        batch = copy.deepcopy(self.data['batches'][2])
        batch['wide_image_step_bound'] -= 1
        with self.assertRaises(AssertionError):
            verify_batch(batch, check_short=False)

    def test_insufficient_image_width_rejected(self):
        batch = copy.deepcopy(self.data['batches'][0])
        batch['wide_image_minimum_width'] -= 1
        with self.assertRaises(AssertionError):
            verify_batch(batch, check_short=False)

    def test_capped_base_cannot_claim_a_bound(self):
        batch = copy.deepcopy(self.data['batches'][3])
        batch['status'] = 'empty_recurrent_core'
        batch['all_width_step_bound'] = 50
        with self.assertRaises(AssertionError):
            verify_batch(batch, check_short=False)

    def test_wrong_small_input_profile_rejected(self):
        batch = copy.deepcopy(self.data['batches'][2])
        batch['small_inputs'][1]['exit_time_histogram']['4'] += 1
        with self.assertRaises(AssertionError):
            verify_batch(batch)

    def test_reduced_cap_stops_without_a_bound(self):
        batch = build_batch(3, candidate_cap=1)
        self.assertEqual(batch['status'], 'candidate_cap_incomplete')
        self.assertEqual(batch['frontier'], {'radius': 1, 'raw_lifts': 9, 'admitted_candidates': 6})
        self.assertNotIn('wide_image_step_bound', batch)


if __name__ == '__main__':
    unittest.main()
