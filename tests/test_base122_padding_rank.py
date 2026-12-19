"""Adversarial tests for the all-width positive half-block cycle exclusion."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from scripts.validate_base122_padding_rank import (
    check_scope, validate, verify_boundary, verify_membership_interface, verify_prefixes,
)


class Base122PaddingRankTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = Path(__file__).resolve().parents[1]
        cls.data = json.loads(gzip.decompress((root/'results/base122_padding_rank_certificate.json.gz').read_bytes()))

    def test_independent_reconstruction(self):
        report = validate(self.data)
        self.assertTrue(report['all_positive_half_block_return_cycles_excluded'])
        self.assertTrue(report['exceptional_modular_block_counts_included'])
        self.assertEqual(report['complete_width_seven_preimages'], 4)

    def test_missing_broad_backward_branch_is_rejected(self):
        layers = copy.deepcopy(self.data['backward_prefix_layers'])
        layers[0]['all_paths'] = [r for r in layers[0]['all_paths'] if r['outer_root'][3] != 0]
        with self.assertRaises(AssertionError):
            verify_prefixes(layers)

    def test_invented_L_compatibility_is_rejected(self):
        layers = copy.deepcopy(self.data['backward_prefix_layers'])
        row = next(r for r in layers[1]['all_paths'] if not r['residual_image_frontier'])
        row['residual_image_frontier'] = [[0, 0, 0, 0, 9]]
        with self.assertRaises(AssertionError):
            verify_prefixes(layers)

    def test_missing_inner_terminal_carry_is_rejected(self):
        layers = copy.deepcopy(self.data['backward_prefix_layers'])
        index = next(i for i, r in enumerate(layers[-1]['all_paths'])
                     if r['residual_image_frontier'] and r['inner_state'][3] == 0)
        layers[-1]['all_paths'].pop(index)
        with self.assertRaises(AssertionError):
            verify_prefixes(layers)

    def test_missing_width_seven_preimage_is_rejected(self):
        data = copy.deepcopy(self.data)
        data['width_seven_boundary_preimages']['sources'].pop()
        with self.assertRaises(AssertionError):
            verify_boundary(data)

    def test_false_boundary_membership_is_rejected(self):
        data = copy.deepcopy(self.data)
        data['width_seven_boundary_preimages']['sources'][0]['belongs_to_L'] = True
        with self.assertRaises(AssertionError):
            verify_boundary(data)

    def test_incorrect_complement_frontier_is_rejected(self):
        data = copy.deepcopy(self.data)
        data['complemented_padding_frontier'][0][-1] += 1
        with self.assertRaises(AssertionError):
            verify_membership_interface(data)

    def test_modular_exception_cannot_be_silently_retained(self):
        with self.assertRaises(AssertionError):
            check_scope(dict(self.data, exceptional_modular_block_counts_included=False))

    def test_unproved_termination_and_other_mechanisms_are_rejected(self):
        for field in ('all_broad_orbits_terminate_asserted', 'all_narrow_orbits_terminate_asserted',
                      'all_self_similarity_mechanisms_excluded_asserted', 'ordinary_lychrel_existence_asserted'):
            with self.subTest(field=field), self.assertRaises(AssertionError):
                check_scope(dict(self.data, **{field: True}))


if __name__ == '__main__':
    unittest.main()
