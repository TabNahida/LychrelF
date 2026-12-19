"""Exact boundary completeness, scope guards, and certified bound controls."""
from copy import deepcopy
from pathlib import Path
import gzip
import json
import unittest

from lychrelf.odd_single_critical_growth import depth_bound
from scripts.validate_odd_single_critical_growth import (
    check_scope, verify_control, verify_data, verify_horizon,
)

ROOT=Path(__file__).resolve().parents[1]


class OddSingleCriticalGrowthTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=json.loads(gzip.decompress((ROOT/'results/odd_single_critical_growth_certificate.json.gz').read_bytes()))

    def test_complete_independent_short_boundary_reconstruction(self):
        report=verify_data(self.data)
        self.assertEqual(report['whole_root_control_bases'],11)
        self.assertEqual(report['exact_short_width_horizons'],44)
        self.assertEqual(report['finite_pullbacks'],110)
        self.assertTrue(report['all_exact_short_width_sources_empty'])
        self.assertFalse(report['unbounded_implication_verified_by_finite_census'])

    def test_missing_fourth_horizon_and_base_are_rejected(self):
        for mutation in ('horizon','base'):
            data=deepcopy(self.data)
            if mutation=='horizon':data['controls'][0]['horizons'].pop()
            else:data['controls'].pop()
            with self.assertRaises(AssertionError):verify_data(data)

    def test_incomplete_target_and_forged_empty_source_are_rejected(self):
        control=self.data['controls'][0]
        for mutation in ('target','source','count'):
            row=deepcopy(control['horizons'][3])
            if mutation=='target':row['roots'][0]=row['roots'][1]
            elif mutation=='source':row['roots'][-1]=row['roots'][0]
            else:row['word_counts'][1]+=1
            with self.assertRaises(AssertionError):
                verify_horizon(row,control['base'],control['stationary_word'],4)

    def test_shifted_boundary_width_is_rejected(self):
        control=self.data['controls'][0]
        row=deepcopy(control['horizons'][2]);row['source_width']-=1
        with self.assertRaises(AssertionError):
            verify_horizon(row,control['base'],control['stationary_word'],3)

    def test_wrong_stationary_word_and_critical_position_are_rejected(self):
        for mutation in ('word','site'):
            row=deepcopy(self.data['controls'][0])
            if mutation=='word':row['stationary_word'][-1]+=1
            else:row['critical_phase']+=1
            with self.assertRaises(AssertionError):verify_control(row,447)

    def test_scope_and_depth_overclaims_are_rejected(self):
        for key in ('time_three_at_width_2L_in_every_base_asserted','depth_bound_claimed_sharp',
                    'all_trajectories_enter_S_asserted','two_critical_sites_asserted',
                    'other_valuations_asserted','arbitrary_Q_termination_asserted',
                    'ordinary_lychrel_existence_asserted'):
            with self.subTest(key=key),self.assertRaises(AssertionError):
                check_scope(dict(self.data,**{key:True}))
        for key,value in (('minimum_initial_width_for_any_S_occurrence','2*L-1'),
                          ('depth_theorem','S-depth d>=1 implies n>=2*L*d'),
                          ('conditional_first_entry_bound',2),('all_initial_widths',False)):
            with self.subTest(key=key),self.assertRaises(AssertionError):
                check_scope(dict(self.data,**{key:value}))

    def test_bound_matches_frozen_base1535_thresholds_and_rejects_invalid_inputs(self):
        for width,bound in ((0,0),(719,0),(720,1),(1436,1),(1437,2),(2154,3)):
            self.assertEqual(depth_bound(360,width),bound)
        for length,width in ((1,0),(True,0),(360,-1),(360,True),(3.5,10)):
            with self.assertRaises(ValueError):depth_bound(length,width)


if __name__=='__main__':unittest.main()
