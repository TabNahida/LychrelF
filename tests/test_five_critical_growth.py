"""Depth-counterexample, complete boundary, and malformed rank controls."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.five_critical_growth import depth_bound, counterexample
from scripts.validate_five_critical_growth import (
    verify_graph, verify_boundary_source_set, verify_boundary_orbits,
    verify_counterexample, check_scope,
)

ROOT = Path(__file__).resolve().parents[1]


class FiveCriticalGrowthTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress(
            (ROOT/'results/five_critical_growth_certificate.json.gz').read_bytes()))

    def test_actual_fifteen_digit_source_breaks_old_depth_bound(self):
        row = json.loads(json.dumps(counterexample()))
        verify_counterexample(row)
        self.assertEqual(row['states'][-1], [1085861373077, 18])
        self.assertLess(row['source_width'], 16*row['target_S_depth'])

    def test_depth_bound_boundary_and_descent_identity(self):
        self.assertEqual([depth_bound(n) for n in (0, 14, 15, 16, 17, 18)], [1, 1, 1, 2, 2, 3])
        for width in (16, 17, 32, 99, 10**12, 10**12+1):
            self.assertEqual(depth_bound(width), 1+depth_bound(width-2))
        for invalid in (-1, 2.0, True):
            with self.assertRaises(ValueError):
                depth_bound(invalid)

    def test_independent_complete_basin(self):
        words, _ = verify_graph(self.data['graph'])
        self.assertEqual(len(words), 9565)
        self.assertEqual(len(self.data['graph']['edges']), 12922)

    def test_complete_boundary_source_set(self):
        words = [tuple(word) for word in self.data['graph']['words']]
        sources = verify_boundary_source_set(words, self.data['boundary'])
        self.assertEqual(len(sources), 3129)

    def test_all_boundary_orbits_fail_and_have_at_most_one_S(self):
        index = {tuple(word): i for i, word in enumerate(self.data['graph']['words'])}
        report = verify_boundary_orbits(self.data['boundary'], index)
        self.assertEqual((report['maximum_successful_maps'], report['maximum_S_depth']), (23, 1))

    def test_missing_preimage_edge_is_rejected(self):
        row = copy.deepcopy(self.data['graph'])
        row['edges'].pop()
        with self.assertRaises(AssertionError):
            verify_graph(row)

    def test_false_shorter_entry_delay_is_rejected(self):
        row = copy.deepcopy(self.data['graph'])
        row['maximum_rank'] = 10
        with self.assertRaises(AssertionError):
            verify_graph(row)

    def test_rank_corruption_is_rejected(self):
        row = copy.deepcopy(self.data['graph'])
        i = next(i for i, rank in enumerate(row['ranks']) if rank == 14)
        row['ranks'][i] = 0
        with self.assertRaises(AssertionError):
            verify_graph(row)

    def test_missing_short_boundary_source_is_rejected(self):
        row = copy.deepcopy(self.data['boundary'])
        row['sources'].pop()
        words = [tuple(word) for word in self.data['graph']['words']]
        with self.assertRaises(AssertionError):
            verify_boundary_source_set(words, row)

    def test_corrupted_boundary_stopping_time_is_rejected(self):
        row = copy.deepcopy(self.data['boundary'])
        row['sources'][0]['successful_maps'] -= 1
        index = {tuple(word): i for i, word in enumerate(self.data['graph']['words'])}
        with self.assertRaises(AssertionError):
            verify_boundary_orbits(row, index)

    def test_counterexample_integer_corruption_is_rejected(self):
        row = copy.deepcopy(self.data['depth_counterexample'])
        row['states'][1][0] += 1
        with self.assertRaises(AssertionError):
            verify_counterexample(row)

    def test_unproved_global_claims_are_rejected(self):
        for key in ('arbitrary_Q_orbit_termination_asserted', 'ordinary_lychrel_existence_asserted',
                    'one_fixed_finite_seed_infinite_survival_asserted',
                    'finite_boundary_checks_used_as_unbounded_proof_without_rank_and_induction'):
            data = dict(self.data)
            data[key] = True
            with self.assertRaises(AssertionError):
                check_scope(data)


if __name__ == '__main__':
    unittest.main()
