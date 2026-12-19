"""Exact language, constructive padding, and rank-obstruction regressions."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.quaternary_normalized_images import accepts, preimage_with_padding, prefix_rank_obstruction
from scripts.validate_quaternary_normalized_images import verify


class QuaternaryNormalizedImagesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).resolve().parents[1]/'results/quaternary_normalized_images_certificate.json.gz'
        with gzip.open(path, 'rt') as stream:
            cls.certificate = json.load(stream)

    def test_complete_independent_validation(self):
        self.assertEqual(verify(self.certificate)['bounded_radial_sources_checked'], 30812)

    def test_sharp_bound_and_empty_boundary(self):
        self.assertTrue(accepts(()))
        self.assertTrue(accepts((), 1))
        self.assertFalse(accepts((), 0))
        self.assertIsNone(preimage_with_padding((), padding=0))
        for padding in range(3):
            self.assertIsNone(preimage_with_padding((0, 4, 0, 2), padding=padding))
        self.assertEqual(preimage_with_padding((0, 4, 0, 2))[1], 13)

    def test_wrong_terminal_label_is_rejected(self):
        altered = copy.deepcopy(self.certificate)
        altered['dfa']['odd_accepting_digits'][0] = [0, 1]
        with self.assertRaises(AssertionError):
            verify(altered, bounded=False)

    def test_missing_transition_is_rejected(self):
        altered = copy.deepcopy(self.certificate)
        altered['dfa']['transitions'][0].pop()
        with self.assertRaises(AssertionError):
            verify(altered, bounded=False)

    def test_false_period_claim_is_rejected(self):
        altered = copy.deepcopy(self.certificate)
        altered['all_normalized_cycles_are_fixed_asserted'] = True
        with self.assertRaises(AssertionError):
            verify(altered, bounded=False)

    def test_prefix_rank_obstruction_is_actual_not_a_full_cycle(self):
        rows = prefix_rank_obstruction()
        self.assertEqual(rows[0]['source_pairs'][:3], rows[1]['target_pairs'][:3])
        self.assertEqual(rows[1]['source_pairs'][:3], rows[0]['target_pairs'][:3])
        self.assertNotEqual(rows[0]['canonical_source'][1], rows[1]['canonical_source'][1])


if __name__ == '__main__':
    unittest.main()
