"""Reject incomplete local proofs and unsupported temporal-limit claims."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.quaternary_temporal_limits import strict_ranks
from scripts.validate_quaternary_temporal_limits import (
    validate, verify_claims, verify_class_graph, verify_controls, verify_local,
)

ROOT = Path(__file__).resolve().parents[1]


class QuaternaryTemporalLimitsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress((ROOT/'results/quaternary_temporal_limits_certificate.json.gz').read_bytes()))

    def test_complete_independent_validation(self):
        result = validate(self.data)
        self.assertEqual(result['complete_local_edges'], 56)
        self.assertEqual(result['live_limit_classes'], 3)

    def test_missing_edge_and_incorrect_rank_rejected(self):
        changed = copy.deepcopy(self.data['local_classes'])
        changed[0]['complete_edges'].pop()
        with self.assertRaises(AssertionError):
            verify_local(changed)
        changed = copy.deepcopy(self.data['local_classes'])
        changed[-1]['strict_symbol_ranks'][4] += 1
        with self.assertRaises(AssertionError):
            verify_local(changed)

    def test_nontrivial_temporal_cycle_is_rejected(self):
        with self.assertRaises(ValueError):
            strict_ranks(3, ((0, 0), (0, 1), (1, 0)))
        self.assertEqual(strict_ranks(3, ((0, 0), (0, 1), (1, 2), (2, 2))), [2, 1, 0])

    def test_wrong_inward_class_and_forbidden_pair_rejected(self):
        classes = verify_local(self.data['local_classes'])
        changed = copy.deepcopy(self.data)
        changed['all_loop_class_transitions'][0][-1] = 'F'
        with self.assertRaises(AssertionError):
            verify_class_graph(changed, classes)
        changed = copy.deepcopy(self.data)
        changed['forbidden_limit_pair'] = [3, 3]
        with self.assertRaises(AssertionError):
            verify_class_graph(changed, classes)

    def test_finite_prefix_digest_mutation_rejected(self):
        changed = copy.deepcopy(self.data['finite_prefix_controls'])
        changed[0]['edges_digest'] = '0'*64
        with self.assertRaises(AssertionError):
            verify_controls(changed)

    def test_stronger_claims_and_missing_time_condition_rejected(self):
        for key in ('uniform_global_stabilization_time_asserted', 'unbounded_head_lengths_excluded',
                    'every_admissible_ray_realized_by_a_finite_seed_asserted',
                    'ordinary_lychrel_existence_or_nonexistence_asserted'):
            changed = copy.deepcopy(self.data)
            changed[key] = True
            with self.assertRaises(AssertionError):
                verify_claims(changed)
        changed = copy.deepcopy(self.data)
        changed['embedding_parameters']['P_times_required_unbounded'] = False
        with self.assertRaises(AssertionError):
            verify_claims(changed)


if __name__ == '__main__':
    unittest.main()
