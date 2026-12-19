"""All-parameter center identities, pumping, and incompatible-carry mutations."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.odd_late_center_words import build, evaluated_stages, source_word
from scripts.validate_odd_late_center_words import verify_data, verify_case, verify_pumping, center_accepted

ROOT=Path(__file__).resolve().parents[1]


class OddLateCenterWordsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=json.loads(json.dumps(build()))
        cls.prior=json.loads(gzip.decompress((ROOT/'results/odd_late_critical_certificate.json.gz').read_bytes()))

    def test_independent_symbolic_and_literal_verification(self):
        result=verify_data(self.data,self.prior)
        self.assertEqual(result['unbounded_pumping_loops'],12)
        self.assertEqual(result['literal_maps'],45)

    def test_changed_affine_digit_and_boundary_carry_are_rejected(self):
        for mutation in ('digit','carry','pending'):
            case=deepcopy(self.data['families'][0]['cases'][3])
            if mutation=='digit':case['rows'][1]['first']['output'][0][2]+=1
            elif mutation=='carry':case['rows'][0]['second']['carries'][-1]^=1
            else:case['stages'][-1][-1][2]+=1
            with self.assertRaises(AssertionError):verify_case(case,0)

    def test_missing_middle_loop_and_false_fixed_carry_are_rejected(self):
        original=self.data['families'][1]
        for mutation in ('omit','carry','position','symbol'):
            proof=deepcopy(original['pumping'])
            if mutation=='omit':proof['addition_loops'].pop()
            elif mutation=='carry':proof['addition_loops'][2]['fixed_carry']^=1
            elif mutation=='position':proof['insertion_index']+=1
            else:proof['addition_loops'][4]['output_symbol'][2]+=1
            with self.assertRaises(AssertionError):verify_pumping(proof,original['cases'][-1],1)

    def test_one_digit_interval_endpoints_have_actual_acceptance(self):
        for k in range(4,17):
            h=3*2**(k-2)
            lo,hi=(h-(k+2)//4,h-1) if k%2==0 else (3*h-1,13*h//4-(k+11)//4)
            self.assertTrue(center_accepted(k,lo));self.assertTrue(center_accepted(k,hi))
            self.assertFalse(center_accepted(k,lo-1));self.assertFalse(center_accepted(k,hi+1))

    def test_pumped_words_match_direct_affine_addition(self):
        from lychrelf.odd_late_center_words import symbolic_case, value
        for k in (4,5,8,9,369,1000):
            h=3*2**(k-2)
            direct=symbolic_case(k%2,37)
            expected=[[value(f,h,k) for f in word] for word in direct['stages']]
            self.assertEqual(evaluated_stages(k%2,37,k),expected)

    def test_false_width_or_global_scope_is_rejected(self):
        for field in ('global_minimum_width_asserted','uniform_maximum_delay_asserted',
                      'arbitrary_Q_termination_asserted','ordinary_lychrel_existence_asserted'):
            data=dict(self.data);data[field]=True
            with self.assertRaises(AssertionError):verify_data(data,self.prior)
        data=dict(self.data);data['all_initial_widths']='n>=2*L'
        with self.assertRaises(AssertionError):verify_data(data,self.prior)

    def test_literal_mismatch_and_missing_short_case_are_rejected(self):
        for mutation in ('literal','short'):
            data=deepcopy(self.data)
            if mutation=='literal':data['literal_controls'][0]['digit_states'][2][-1]^=1
            else:data['families'][0]['cases'].pop(0)
            with self.assertRaises(AssertionError):verify_data(data,self.prior)
        for n in (0,-1,True):
            with self.assertRaises(ValueError):source_word(0,n)


if __name__=='__main__':unittest.main()
