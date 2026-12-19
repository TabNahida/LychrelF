"""Regression and mutation checks for exact normalized spatial lifting."""
from collections import defaultdict
import copy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.base122_spatial_normalization import (
    ROOT, S, decode, endpoint_swap, lift_words, paired_step, reduced_columns,
)
from scripts.validate_base122_spatial_normalization import (
    CERTIFICATE, reconstructed_columns, verify, verify_graph, verify_scope,
)
from scripts.validate_base122_carry_normal_form import raw_columns


class SpatialNormalizationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = Path(__file__).resolve().parents[1]
        cls.data = json.loads(gzip.decompress((root/CERTIFICATE).read_bytes()))

    def test_complete_independent_column_relation(self):
        self.assertEqual(tuple(reduced_columns()), reconstructed_columns())

    def test_every_paired_label_is_deterministic(self):
        for q, x, target, y, f in reconstructed_columns():
            self.assertEqual(paired_step(q, x, y), (target, f))

    def test_endpoint_involution_all_bases_two_through_257(self):
        for base in range(2, 258):
            for r in range(-1, base+1):
                self.assertEqual(endpoint_swap(endpoint_swap(r, base), base), r)
        for r in (-2, 123):
            with self.assertRaises(ValueError):
                endpoint_swap(r)

    def test_complete_root_two_column_critical_extensions(self):
        outgoing = defaultdict(list)
        for q, x, target, y in raw_columns():
            outgoing[q].append((x, target, y))
        expected = defaultdict(set)
        exceptions = 0
        for root in (147, 171):
            for x, q, y in outgoing[root]:
                for x2, target, y2 in outgoing[q]:
                    if x2 not in (60, 121, 182):
                        continue
                    expected[(x, x2), (y, y2)].add((root, q, target))
                    a, d, e, f, k = (q&1, q>>1&1, q>>2&1, q>>3&1, q>>4)
                    A, E = target&1, target>>2&1
                    exceptions += A != d or E != f
        self.assertGreater(exceptions, 0)
        for (source, output), paths in expected.items():
            self.assertEqual(set(lift_words(source, output)), paths)
            self.assertLessEqual(len(paths), 2)

    def test_stationary_word_lifts_at_arbitrary_tested_depth(self):
        for length in (1, 4, 8, 9, 31, 128):
            word = (S*((length+7)//8))[:length]
            paths = lift_words(word, word)
            self.assertTrue(paths)
            self.assertLessEqual(len(paths), 2)
            self.assertTrue(all(path[:-1] == paths[0][:-1] for path in paths))

    def test_all_121_raw_fixed_column_is_retained(self):
        # Raw q=(0,1,0,1,0) normalizes to Q=(0,1,0,-1), code 2.
        self.assertEqual(paired_step(2, 121, 121), (2, 1))
        self.assertEqual(decode(2), (0, 1, 0, -1))
        self.assertIsNone(paired_step(ROOT, 0, 121))

    def test_complete_graphs_and_scope(self):
        records = verify(self.data, bindings=False)
        self.assertEqual([r['period'] for r in records], list(range(1, 10))+[11, 12])

    def test_rank_mutation_rejected(self):
        record = copy.deepcopy(self.data['graphs'][-2])
        index = next(i for i, rank in enumerate(record['ranks']) if rank >= 0)
        record['ranks'][index] += 1
        with self.assertRaises(AssertionError):
            verify_graph(record)

    def test_edge_rotation_mutation_rejected(self):
        record = copy.deepcopy(self.data['graphs'][-2])
        record['edges'][0][3] = (record['edges'][0][3]+1) % record['period']
        with self.assertRaises(AssertionError):
            verify_graph(record)

    def test_scope_types_and_period_gap_rejected(self):
        mutations = [('paired_label_deterministic', 1),
                     ('normalized_legal_states', 984.0),
                     ('infinite_paired_path_raw_lifts_exactly', True),
                     ('completed_periods', list(range(1, 13))),
                     ('periodic_limit_scope', [True]+list(range(2, 10))+[11, 12])]
        for key, value in mutations:
            mutated = dict(self.data)
            mutated[key] = value
            with self.assertRaises(AssertionError):
                verify_scope(mutated)

    def test_scope_overclaims_rejected(self):
        for key in ('period_ten_classified', 'all_period_periodic_limits_excluded',
                    'all_width_termination_asserted', 'finite_center_acceptance_inferred',
                    'ordinary_lychrel_existence_asserted'):
            mutated = dict(self.data)
            mutated[key] = True
            with self.assertRaises(AssertionError):
                verify(mutated, bindings=False)


if __name__ == '__main__':
    unittest.main()
