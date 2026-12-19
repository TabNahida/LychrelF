"""Boundary and literal controls for critical-head branch and image claims."""
from copy import deepcopy
import json
import unittest

from lychrelf.critical_head_defects import (
    all_center_output, base122_entry_witness, certificate, complete_constants,
    image_predecessor_product, image_tail, literal_controls,
)
from lychrelf.even_auxiliary_growth import pad, q
from scripts.validate_critical_head_defects import verify_payload


class CriticalHeadDefectsTests(unittest.TestCase):
    def test_complete_literal_branch_controls(self):
        for row in literal_controls():
            self.assertTrue(all(row['branch_counts'].values()))

    def test_empty_center_is_defined_outer_failure_branch(self):
        for base in (6, 122, 140):
            data = complete_constants(base)
            expected = all_center_output(data, 0, 0)
            self.assertEqual(expected['branch'], 'first_sum_does_not_overflow')
            self.assertEqual(q(*pad(data['pattern'], 0, 0, base), base),
                             (expected['value'], expected['width']))

    def test_additional_first_entry_critical_heads(self):
        for base in (36, 62, 68, 86):
            data = complete_constants(base)
            for width in (0, 1, 4):
                for value in {0, base**width//2, base**width-1}:
                    expected = all_center_output(data, value, width)
                    self.assertEqual(q(*pad(data['pattern'], value, width, base), base),
                                     (expected['value'], expected['width']))

    def test_tail_fixed_point_and_finite_center_boundaries(self):
        self.assertEqual(image_tail(6)['cycle_start'], 4)
        for base in (122, 140):
            row = image_tail(base)
            self.assertEqual(row['cycle_start'], 0)
            self.assertEqual(row['two_digit_center_low_digits_at_stability'], list(range(1, base, 2)))

    def test_complete_source_image_product(self):
        for base in (6, 140):
            self.assertTrue(image_predecessor_product(base)['image_source_prefix_forced_equal_to_head'])
        self.assertFalse(image_predecessor_product(122)['image_source_prefix_forced_equal_to_head'])

    def test_base122_literal_counterexample(self):
        row = base122_entry_witness()
        self.assertTrue(row['backward_head_persistence_refuted'])
        self.assertFalse(row['exit_then_reentry_asserted'])

    def test_independent_validator_and_rejections(self):
        data = json.loads(json.dumps(certificate()))
        self.assertEqual(verify_payload(data)['product_layer_states'], 3507)
        for key in ('base122_backward_persistence', 'outer_source_domain_equivalence',
                    'infinite_finite_Q_seed_asserted'):
            changed = deepcopy(data)
            changed[key] = True
            with self.subTest(key=key), self.assertRaises(AssertionError):
                verify_payload(changed)
        changed = deepcopy(data)
        changed['image_predecessor_products'][2]['layers'][-1]['states'].pop()
        with self.assertRaises(AssertionError):
            verify_payload(changed)
        changed = deepcopy(data)
        changed['image_tail_languages'][1]['cycle_start'] = 1
        with self.assertRaises(AssertionError):
            verify_payload(changed)
        changed = deepcopy(data)
        changed['base122_entry_witness']['initial'][0] += 1
        with self.assertRaises(AssertionError):
            verify_payload(changed)


if __name__ == '__main__':
    unittest.main()
