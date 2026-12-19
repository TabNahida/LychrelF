"""Adversarial tests for the all-depth recurrent-interface proof."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from scripts.validate_quaternary_period_collapse import (
    acyclic_ranks, check_scope, cyclic_sccs, validate, verify_interfaces, verify_small,
)


class QuaternaryPeriodCollapseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).resolve().parents[1]/'results/quaternary_period_collapse_certificate.json.gz'
        cls.data = json.loads(gzip.decompress(path.read_bytes()))

    def test_complete_independent_reconstruction(self):
        report = validate(self.data)
        self.assertEqual(report['interfaces']['profiles'], 26)
        self.assertTrue(report['all_positive_period_growth_languages_equal_L1'])

    def test_singleton_self_loops_are_retained(self):
        self.assertEqual(cyclic_sccs([(0, 0), (1, 2), (2, 1), (3, 4)]), ((0,), (1, 2)))

    def test_missing_recurrent_child_is_rejected(self):
        altered = copy.deepcopy(self.data['interfaces'])
        altered['profiles'][0]['children'].clear()
        with self.assertRaises(AssertionError):
            verify_interfaces(altered)

    def test_missing_carry_arc_is_rejected(self):
        altered = copy.deepcopy(self.data['interfaces'])
        altered['profiles'][0]['arcs'].pop()
        with self.assertRaises((AssertionError, KeyError)):
            verify_interfaces(altered)

    def test_wrong_odd_central_closure_is_rejected(self):
        altered = copy.deepcopy(self.data['interfaces'])
        altered['profiles'][1]['odd_terminal_edges'].clear()
        with self.assertRaises(AssertionError):
            verify_interfaces(altered)

    def test_nontrivial_terminal_cycle_is_rejected(self):
        with self.assertRaises(AssertionError):
            acyclic_ranks([((0, 1), (0, 2)), ((0, 2), (0, 1))])

    def test_small_boundary_cannot_be_omitted(self):
        with self.assertRaises((AssertionError, IndexError)):
            verify_small(self.data['small_centers'][1:])

    def test_no_ordinary_lychrel_claim(self):
        altered = dict(self.data)
        altered['ordinary_lychrel_existence_asserted'] = True
        with self.assertRaises(AssertionError):
            check_scope(altered)


if __name__ == '__main__':
    unittest.main()
