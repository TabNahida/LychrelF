"""Exact frontier mutations and literal checks for the sharp narrow bound."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest

from scripts.validate_base122_narrow_sharp import (
    check_scope, frozen_ranks, validate, verify_exclusions, verify_ranks,
    verify_witness,
)

ROOT = Path(__file__).resolve().parents[1]


class NarrowSharpTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = ROOT/'results/base122_narrow_sharp_certificate.json.gz'
        if path.exists():
            cls.data = json.loads(gzip.decompress(path.read_bytes()))
        else:
            from lychrelf.base122_narrow_sharp import build
            cls.data = json.loads(json.dumps(build()))
        cls.ranks = frozen_ranks()
        frozen = json.loads(gzip.decompress(
            (ROOT/'results/base122_rank_zero_certificate.json.gz').read_bytes()))
        cls.graph = frozen['refined_graph']
        recurrent = json.loads(gzip.decompress(
            (ROOT/'results/base122_recurrent_centers_certificate.json.gz').read_bytes()))
        cls.live = {0: {()}}
        cls.live.update({row['depth']: {tuple(word) for word in row['live_vertices']}
                         for row in recurrent['prefix_layers'][:4]})

    def test_independent_complete_reconstruction(self):
        report = validate(self.data, bindings=False)
        self.assertEqual(report['maximum_consecutive_narrow_maps'], 24)
        self.assertEqual(report['exclusions']['word_occurrences'], 163)
        self.assertEqual(report['exclusions']['complete_endpoint_occurrences'], 652)
        self.assertEqual(report['literal_maps_replayed'], 70)

    def test_lost_frontier_word_rejected(self):
        records = deepcopy(self.data['exclusions'])
        records[0]['layers'][6]['words'].pop()
        with self.assertRaises(AssertionError):
            verify_exclusions(records, self.ranks)

    def test_lost_endpoint_including_discarded_paths_rejected(self):
        records = deepcopy(self.data['exclusions'])
        layer = records[0]['layers'][-2]
        self.assertTrue(layer['endpoints'])
        self.assertEqual(layer['next_words'], [])
        layer['endpoints'].pop()
        with self.assertRaises(AssertionError):
            verify_exclusions(records, self.ranks)

    def test_corrupted_terminal_carry_rejected(self):
        records = deepcopy(self.data['exclusions'])
        records[0]['layers'][0]['endpoints'][0][2][0] ^= 1
        with self.assertRaises(AssertionError):
            verify_exclusions(records, self.ranks)

    def test_lost_image_frontier_rejected(self):
        records = deepcopy(self.data['exclusions'])
        records[1]['layers'][0]['image_frontiers'][0] = []
        with self.assertRaises(AssertionError):
            verify_exclusions(records, self.ranks)

    def test_weakened_rank_deadline_rejected(self):
        records = deepcopy(self.data['exclusions'])
        records[0]['layers'][4]['minimum_required_rank'] -= 1
        with self.assertRaises(AssertionError):
            verify_exclusions(records, self.ranks)

    def test_forged_retained_target_rejected(self):
        records = deepcopy(self.data['exclusions'])
        records[0]['layers'][0]['next_words'] = []
        with self.assertRaises(AssertionError):
            verify_exclusions(records, self.ranks)

    def test_missing_second_starting_class_rejected(self):
        with self.assertRaises(AssertionError):
            verify_exclusions(self.data['exclusions'][:1], self.ranks)

    def test_missing_final_empty_frontier_rejected(self):
        records = deepcopy(self.data['exclusions'])
        records[1]['layers'].pop()
        with self.assertRaises(AssertionError):
            verify_exclusions(records, self.ranks)

    def test_changed_frozen_rank_rejected(self):
        graph = deepcopy(self.graph)
        bound = next(row for row in graph['branch_bounds']
                     if row['scope'] == 'all' and row['branch'] == 1)
        bound['ranks'][0][1] += 1
        with self.assertRaises(AssertionError):
            verify_ranks(graph, self.live)

    def test_literal_state_branch_and_domain_mutations_rejected(self):
        for field in ('state', 'next_branch', 'belongs_to_L', 'rank_zero'):
            with self.subTest(field=field):
                rows = deepcopy(self.data['witness'])
                if field == 'state':
                    rows[17][field][0] += 1
                elif field == 'next_branch':
                    rows[24][field] = 1
                else:
                    rows[17][field] = False
                with self.assertRaises(AssertionError):
                    verify_witness(rows)

    def test_truncated_literal_trace_rejected(self):
        with self.assertRaises(AssertionError):
            verify_witness(self.data['witness'][:-1])

    def test_width_and_rank_hypotheses_required(self):
        mutations = {'minimum_width': 7, 'requires_rank_zero': False,
                     'requires_exact_image_language_L': False}
        for field, value in mutations.items():
            with self.subTest(field=field), self.assertRaises(AssertionError):
                check_scope(dict(self.data, **{field: value}))

    def test_bound_and_sharpness_cannot_change(self):
        for field, value in (('target_run', 24), ('maximum_consecutive_narrow_maps', 23),
                             ('bound_sharp', False)):
            with self.subTest(field=field), self.assertRaises(AssertionError):
                check_scope(dict(self.data, **{field: value}))

    def test_overclaims_rejected(self):
        for field in ('all_width_termination_asserted', 'ordinary_lychrel_existence_asserted',
                      'arbitrary_quotient_paths_asserted_realizable', 'uses_solver_unsat_as_proof'):
            with self.subTest(field=field), self.assertRaises(AssertionError):
                check_scope(dict(self.data, **{field: True}))

    def test_inadequate_short_width_corollary_rejected(self):
        with self.assertRaises(AssertionError):
            check_scope(dict(self.data, all_width_rank_zero_bound='24'))


if __name__ == '__main__':
    unittest.main()
