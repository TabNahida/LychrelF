"""Complete language checks, central boundary controls, and falsified claims."""
import copy
import gzip
from itertools import product
import json
from pathlib import Path
import unittest

from lychrelf.critical_odd_growth import LanguageDAG, depth_bound, BASES
from scripts.validate_critical_odd_growth import (
    AuditLanguages, verify_base, verify_counterexample, verify_failed_cutoff,
    check_scope, literal_q,
)

ROOT = Path(__file__).resolve().parents[1]


def radial_words(base, width):
    alphabets = [range(2*base-1)]*(width//2)+([range(base)] if width % 2 else [])
    return product(*alphabets)


def realize(word, base, width):
    pairs = word[:width//2]
    low = [min(x, base-1) for x in pairs]
    high = [x-y for x, y in zip(pairs, low)]
    return low+([word[-1]] if width % 2 else [])+high[::-1]


def radial(word):
    return tuple(word[i]+word[-1-i] for i in range(len(word)//2))+(tuple([word[len(word)//2]]) if len(word) % 2 else ())


class CriticalOddGrowthTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress(
            (ROOT/'results/critical_odd_growth_certificate.json.gz').read_bytes()))

    def test_independent_complete_languages_all_eight_bases(self):
        reports = [verify_base(row) for row in self.data['bases']]
        self.assertEqual(sum(row['certificate_nodes'] for row in reports), 4800)

    def test_finite_preimages_match_literal_maps_both_width_parities(self):
        for base in (3, 5):
            for width in range(6):
                producer, audit = LanguageDAG(base), AuditLanguages(base)
                wanted = {word for word in radial_words(base, width+1) if sum(word) % 3 == 0}
                ptarget = atarget = 0
                for word in wanted:
                    ptarget = producer.union(ptarget, producer.singleton(word))
                    atarget = audit.join(atarget, audit.singleton(word))
                psource = producer.finite_preimage(ptarget, width)
                asource = audit.predecessor(atarget, width)
                for word in radial_words(base, width):
                    output = literal_q(realize(word, base, width), base)
                    expected = output is not None and radial(output) in wanted
                    self.assertEqual(producer.contains(psource, word), expected)
                    self.assertEqual(audit.accepts(asource, word), expected)

    def test_depth_bound_threshold_and_descent(self):
        for row in self.data['bases']:
            base = row['base']
            threshold = row['minimum_initial_width_for_positive_depth']
            decrease = row['minimum_width_decrease_per_stripping']
            self.assertEqual(depth_bound(base, threshold-1), 0)
            self.assertEqual(depth_bound(base, threshold), 1)
            self.assertEqual(depth_bound(base, threshold+decrease), 2)
            for width in (threshold, threshold+decrease-1, 10**12):
                self.assertEqual(depth_bound(base, width), 1+depth_bound(base, width-decrease))
        for invalid in (-1, True, 2.0):
            with self.assertRaises(ValueError):
                depth_bound(51, invalid)
        with self.assertRaises(ValueError):
            depth_bound(5, 100)

    def test_literal_base51_old_depth_bound_counterexample(self):
        verify_counterexample(self.data['base51_counterexample'])

    def test_short_seed_exceeds_discarded_one_hundred_map_cutoff(self):
        verify_failed_cutoff(self.data['failed_short_survival_cutoff'])

    def test_missing_language_edge_is_rejected(self):
        row = copy.deepcopy(self.data['bases'][0])
        root = row['avoiding_roots'][1]
        row['nodes'][root].pop()
        with self.assertRaises(AssertionError):
            verify_base(row)

    def test_false_smaller_temporal_rank_is_rejected(self):
        row = copy.deepcopy(self.data['bases'][0])
        row['maximum_entry_delay'] = 5
        with self.assertRaises(AssertionError):
            verify_base(row)

    def test_false_empty_first_base51_boundary_is_rejected(self):
        row = copy.deepcopy(self.data['bases'][0])
        row['boundary'][0]['root'] = 0
        row['boundary'][0]['radial_source_count'] = 0
        with self.assertRaises(AssertionError):
            verify_base(row)

    def test_omitted_final_boundary_closure_is_rejected(self):
        row = copy.deepcopy(self.data['bases'][0])
        row['boundary'].pop()
        with self.assertRaises(AssertionError):
            verify_base(row)

    def test_counterexample_integer_corruption_is_rejected(self):
        row = copy.deepcopy(self.data['base51_counterexample'])
        row['states'][2][0] += 1
        with self.assertRaises(AssertionError):
            verify_counterexample(row)

    def test_unproved_global_claims_are_rejected(self):
        for key in ('arbitrary_Q_orbit_termination_asserted', 'ordinary_lychrel_existence_asserted',
                    'all_critical_odd_bases_without_base_bound_asserted', 'finite_prefix_paths_used_as_actual_orbits'):
            data = dict(self.data)
            data[key] = True
            with self.assertRaises(AssertionError):
                check_scope(data)


if __name__ == '__main__':
    unittest.main()
