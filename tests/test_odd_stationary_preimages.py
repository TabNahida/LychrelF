"""All-parameter edge checks, exact languages, and deliberately false claims."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.odd_stationary_preimages import predecessor_language
from scripts.validate_odd_stationary_preimages import verify_symbolic,verify_base,check_scope

ROOT=Path(__file__).resolve().parents[1]


class OddStationaryPreimageTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=json.loads(gzip.decompress((ROOT/'results/odd_stationary_preimages_certificate.json.gz').read_bytes()))

    def test_unbounded_symbolic_necessity_and_sufficiency(self):
        self.assertEqual(verify_symbolic(self.data['symbolic'])['excluded_violation_systems'],3200)

    def test_complete_forward_languages_and_short_boundaries(self):
        reports=[verify_base(row) for row in self.data['finite_controls']]
        self.assertEqual(len(reports),59)

    def test_critical_counts_are_smaller_than_independent_product(self):
        counts={row['base']:row for row in self.data['finite_controls']}
        self.assertEqual(counts[5]['predecessor_word_count'],100)
        self.assertEqual(counts[51]['predecessor_word_count'],26843545600)
        self.assertEqual(counts[767]['predecessor_word_count'],46116860184273879040)
        self.assertEqual(counts[19]['predecessor_word_count'],2**3)
        for row in counts.values():
            if row['critical_sites']:
                self.assertLess(row['predecessor_word_count'],2**row['pair_count'])

    def test_missing_edge_rejected(self):
        row=copy.deepcopy(self.data['finite_controls'][0])
        row['nodes'][row['root']].pop()
        with self.assertRaises(AssertionError):
            verify_base(row)

    def test_critical_rule_or_count_corruption_rejected(self):
        for field in ('critical_sites','predecessor_word_count'):
            row=copy.deepcopy(self.data['finite_controls'][0])
            if field=='critical_sites':
                row[field][0][1]^=1
            else:
                row[field]+=1
            with self.assertRaises(AssertionError):
                verify_base(row)

    def test_omitted_parameter_case_rejected(self):
        row=copy.deepcopy(self.data['symbolic'])
        row['necessary_cases'].pop(0)
        with self.assertRaises(AssertionError):
            verify_symbolic(row)

    def test_temporal_and_ordinary_overclaims_rejected(self):
        for key in ('all_critical_temporal_entry_delays_bounded_asserted',
                    'all_critical_growth_cycles_excluded_asserted','all_Q_orbits_terminate_asserted',
                    'ordinary_lychrel_existence_asserted'):
            data=dict(self.data)
            data[key]=True
            with self.assertRaises(AssertionError):
                check_scope(data)

    def test_invalid_base_arguments_rejected(self):
        for base in (True,3,7,4,5.0,-1):
            with self.assertRaises(ValueError):
                predecessor_language(base)


if __name__=='__main__':
    unittest.main()
