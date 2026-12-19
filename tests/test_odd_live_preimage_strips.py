"""Exact-language, exceptional-boundary, and all-parameter proof regressions."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.critical_odd_growth import LanguageDAG
from lychrelf.odd_repeated_preimage_strips import language_root, second_predecessor_graph
from lychrelf.odd_live_preimage_strips import (
    aligned_second_predecessor_graph, exact_height_states, dead_endpoint_inequalities,
)
from scripts.validate_odd_live_preimage_strips import verify_base, check_dead_inequalities

ROOT = Path(__file__).resolve().parents[1]


class OddLivePreimageStripsTests(unittest.TestCase):
    def test_exact_three_height_candidate_bound_including_large_bases(self):
        for base in (5, 9, 51, 767, 10**60+1):
            m = base//2
            for r in {0, 1, m-2, m-1, m, m+1, m+2, base-2, base-1}:
                states = exact_height_states(base, r)
                self.assertLessEqual(len(states), 40)
                self.assertEqual(len(states), len(set(states)))
                for h, (_, _, e, f, p) in states:
                    self.assertEqual(p+e-f, r+m*h)
            self.assertEqual(len(exact_height_states(base, m)), 40)

    def test_complete_language_equality_above_five_and_strict_exception(self):
        for base in (5, 9, 13, 51, 75, 147, 767):
            for avoid in (False, True):
                dag = LanguageDAG(base)
                old = language_root(second_predecessor_graph(base, avoid), dag)
                graph = aligned_second_predecessor_graph(base, avoid)
                new = language_root(graph, dag)
                self.assertFalse(dag.difference(new, old))
                self.assertEqual(graph['equals_complete_second_preimage_language'], base > 5)
                if base == 5:
                    self.assertTrue(dag.difference(old, new))
                else:
                    self.assertEqual(new, old)
        for name in ('union', 'difference', 'count', 'preimage', 'finite_preimage'):
            getattr(LanguageDAG, name).cache_clear()

    def test_unbounded_dead_endpoint_inequalities_and_false_margin(self):
        rows = dead_endpoint_inequalities()
        self.assertEqual(check_dead_inequalities(rows), 16)
        rows[0][-1] -= 1
        with self.assertRaises(AssertionError):
            check_dead_inequalities(rows)

    def test_independent_raw_graph_validation(self):
        data = json.loads(gzip.decompress((ROOT/'results/odd_live_preimage_strips_certificate.json.gz').read_bytes()))
        for row in data['bases']:
            if row['base'] in (5, 13, 51, 767):
                verify_base(row)

    def test_missing_switch_or_false_language_count_is_rejected(self):
        data = json.loads(gzip.decompress((ROOT/'results/odd_live_preimage_strips_certificate.json.gz').read_bytes()))
        original = next(row for row in data['bases'] if row['base'] == 5)
        for field in ('removed_second_switch_edges', 'accepted_final_second_switch_edges', 'accepted_words'):
            row = deepcopy(original)
            row['controls'][0][field] -= 1
            with self.assertRaises(AssertionError):
                verify_base(row)

    def test_false_final_exception_witness_is_rejected(self):
        data = json.loads(gzip.decompress((ROOT/'results/odd_live_preimage_strips_certificate.json.gz').read_bytes()))
        row = deepcopy(next(row for row in data['bases'] if row['base'] == 5))
        row['controls'][0]['final_switch_witness']['states'][-1][2][-1] -= 1
        with self.assertRaises(AssertionError):
            verify_base(row)


if __name__ == '__main__':
    unittest.main()
