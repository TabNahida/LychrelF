"""Exact ancestry controls and rejection of unsupported broader conclusions."""
import copy
import unittest

from lychrelf.base122_image_depths import (
    direct_accepts, literal_replay, preimage, reduced_accepts,
)
from lychrelf.base122_center_images import radial, twisted
from scripts.validate_base122_image_depths import (
    CERTIFICATE, check_scope, read, verify, verify_controls, verify_ordinary,
)


class ImageDepthTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = read(CERTIFICATE)

    def test_independent_reconstruction(self):
        report = verify(self.data)
        self.assertEqual(report['complete_padded_residual_cases'], 360144)
        self.assertEqual(report['ordinary_image_targets_checked'], 356244)

    def test_empty_center_has_only_one_padded_ancestry_step(self):
        for k in range(1, 5):
            self.assertTrue(direct_accepts((), None, 1, k))
            self.assertFalse(direct_accepts((), None, 2, k))

    def test_sharp_boundary_witnesses_replay(self):
        for n, center in enumerate(self.data['empty_center_orbit']):
            pairs, middle = radial(*center)
            self.assertTrue(reduced_accepts(pairs, middle, n+1))
            self.assertFalse(reduced_accepts(pairs, middle, n+2))
            for k in (1, 2):
                source = preimage(pairs, middle, n+1, k)
                self.assertIsNotNone(source)
                orbit = literal_replay(source, n+1)
                self.assertEqual(radial(*orbit[-1]), twisted(pairs, middle, k))

    def test_false_image_count_is_rejected(self):
        rows = copy.deepcopy(self.data['controls'])
        rows[0]['accepted'] += 1
        with self.assertRaises(AssertionError):
            verify_controls(rows)

    def test_missing_empty_source_image_is_rejected(self):
        rows = copy.deepcopy(self.data['ordinary_controls'])
        rows[1]['image_radials'].clear()
        with self.assertRaises(AssertionError):
            verify_ordinary(rows)

    def test_invalid_depth_is_rejected(self):
        for function in (direct_accepts, reduced_accepts, preimage):
            for depth in (0, -1, True):
                with self.assertRaises(ValueError):
                    function((), None, depth)

    def test_global_termination_and_all_periodic_limits_are_not_claimed(self):
        for field in ('all_coordinatewise_period_four_limits_excluded',
                      'all_width_termination_asserted', 'ordinary_lychrel_existence_asserted'):
            with self.subTest(field=field), self.assertRaises(AssertionError):
                check_scope(dict(self.data, **{field: True}))


if __name__ == '__main__':
    unittest.main()
