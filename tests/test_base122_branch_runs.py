"""Mutation checks for branch bounds and their necessary hypotheses."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from scripts.validate_base122_branch_runs import validate, verify_quotient, verify_trace, check_scope


class BranchRunTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).resolve().parents[1]/'results/base122_branch_runs_certificate.json.gz'
        cls.data = json.loads(gzip.decompress(path.read_bytes()))

    def test_independent_reconstruction(self):
        report = validate(self.data)
        self.assertEqual(report['sharp_broad_only_run'], 10)
        self.assertEqual(report['literal_maps_replayed'], 248)

    def test_lost_local_carry_path_rejected(self):
        graph = copy.deepcopy(self.data['broad_only_quotient'])
        graph['layers'][1]['generated_arcs'].pop()
        with self.assertRaises(AssertionError):
            verify_quotient(graph)

    def test_forged_image_frontier_rejected(self):
        graph = copy.deepcopy(self.data['broad_only_quotient'])
        graph['source_image_frontiers'][0] = []
        with self.assertRaises(AssertionError):
            verify_quotient(graph)

    def test_shortened_run_bound_rejected(self):
        graph = copy.deepcopy(self.data['broad_only_quotient'])
        graph['maximum_run'] = 9
        with self.assertRaises(AssertionError):
            verify_quotient(graph)

    def test_changed_literal_branch_rejected(self):
        trace = copy.deepcopy(self.data['sharp_broad_only_trace'])
        trace[9]['next_branch'] = 1
        with self.assertRaises(AssertionError):
            verify_trace(trace, (69009787, 4), 0, 10, 28, 0)

    def test_truncated_trace_cannot_certify_termination(self):
        trace = copy.deepcopy(self.data['rank_one_counterexample_trace'])[:-1]
        with self.assertRaises(AssertionError):
            verify_trace(trace, (467020636785735066895, 10), 1, 95, 150, 1)

    def test_rank_hypothesis_and_sharpness_not_silently_strengthened(self):
        for field in ('rank_zero_hypothesis_can_be_dropped', 'narrow_bound_26_actual_sharpness_asserted'):
            with self.subTest(field=field), self.assertRaises(AssertionError):
                check_scope(dict(self.data, **{field: True}))

    def test_global_termination_and_existence_not_claimed(self):
        for field in ('all_broad_orbits_terminate_asserted', 'ordinary_lychrel_existence_asserted'):
            with self.subTest(field=field), self.assertRaises(AssertionError):
                check_scope(dict(self.data, **{field: True}))


if __name__ == '__main__':
    unittest.main()
