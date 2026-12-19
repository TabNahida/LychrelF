"""Reject unjustified strengthening of the cross-package finite bound."""
import copy
import unittest

from scripts.validate_base122_combined_bounds import derive, literal_controls, read


class CombinedBoundsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.recurrent = read('results/base122_recurrent_centers_certificate.json.gz')
        cls.search = read('results/base122_center_search_certificate.json.gz')

    def test_bounds_and_exact_scopes(self):
        rows, bounds = derive(self.recurrent, self.search)
        self.assertEqual(max(bounds), 314)
        self.assertEqual([r['residual_mod123'] for r in rows], [112, None, 112, None, 112, None, 112])

    def test_residue_arithmetic(self):
        self.assertEqual(literal_controls()['odd_width_radial_padding_sources'], 29768)

    def test_cap_survivor_invalidates_termination(self):
        search = copy.deepcopy(self.search)
        search['census'][7]['survivors'] = 1
        with self.assertRaises(AssertionError):
            derive(self.recurrent, search)

    def test_extra_mod121_filter_invalidates_coverage(self):
        search = copy.deepcopy(self.search)
        search['census'][6]['modulus'] = 121
        with self.assertRaises(AssertionError):
            derive(self.recurrent, search)

    def test_missing_row_invalidates_coverage(self):
        search = copy.deepcopy(self.search)
        search['census'].pop(5)
        with self.assertRaises(AssertionError):
            derive(self.recurrent, search)

    def test_escape_rank_and_threshold_are_not_interchangeable(self):
        for field, value in [('maximum_dead_prefix_rank', 26), ('departure_rank', 27),
                             ('finite_forcing_successful_maps', 28)]:
            with self.subTest(field=field), self.assertRaises(AssertionError):
                derive(dict(self.recurrent, **{field: value}), self.search)


if __name__ == '__main__':
    unittest.main()
