"""Check overflow defects, stationary-family limits, and critical-tail domains."""
import unittest
from lychrelf.even_auxiliary_growth import (
    classify,construct_ray,two_branch_constants,q,critical,pad,prefix,reverse,
    critical_head_constants,stationary_central_mismatch,failure_witness,
    nineteen_obstruction_counterexample,
)


class EvenAuxiliaryGrowthTests(unittest.TestCase):
    def test_all_selected_even_root_returns_have_half_base_final_pair(self):
        for base in range(4,151,2):
            if classify(base)['outcome']=='root_cycle':
                row=two_branch_constants(base)
                self.assertEqual(row['last_pair'],base//2)
                self.assertTrue(row['unchanged_output_padding_iff_inner_Q_defined'])

    def test_inner_overflow_changes_exactly_last_padding_pair(self):
        for base in (4,12,14,24,34):
            pattern=tuple(construct_ray(base)['period'])
            self.assertIsNone(q(base-1,1,base))
            result=q(*pad(pattern,base-1,1,base),base)
            self.assertIsNotNone(result)
            self.assertEqual(prefix(*result,len(pattern),base),pattern[:-1]+(base//2+1,))

    def test_empty_center_transports_into_literal_one(self):
        for base in (4,12,14,24,34):
            pattern=tuple(construct_ray(base)['period']);length=len(pattern)
            result=q(*pad(pattern,0,0,base),base)
            self.assertEqual(prefix(*result,length,base),pattern)
            self.assertEqual(result[0]//base**length%base,1)

    def test_stationary_central_mismatch_has_base_four_exception(self):
        for base in (4,12,14,24,34):
            record=stationary_central_mismatch(base)
            self.assertEqual(record['fully_stationary_orbit_obstructed'],base!=4)
        self.assertEqual(classify(8)['outcome'],'obstruction')

    def test_base_nineteen_depth_obstruction_cannot_be_transferred(self):
        record=nineteen_obstruction_counterexample()
        self.assertLess(record['source'][1],2*len(record['padding']))
        self.assertFalse(record['nineteen_source_width_bound_transfers_to_this_base'])

    def test_repdigit_coefficient_conditions_leave_only_base_four(self):
        candidates=[]
        for base in range(2,65):
            for digit in range(1,base):
                if 2*digit>=base:continue
                matches=True
                for width in (2,3):
                    source=digit*(base**width-1)//(base-1)
                    target=digit*(base**(width+1)-1)//(base-1)
                    matches &= q(source,width,base)==(target,width+1)
                if matches:candidates.append((base,digit))
        self.assertEqual(candidates,[(4,1)])

    def test_critical_padding_preserves_success_and_failure_domains(self):
        for base in (2,6,122,140):
            for width in (0,1):
                for value in range(base**width):
                    inner=critical(value,width,base)
                    outer=critical(*pad((base-1,),value,width,base),base)
                    self.assertEqual(inner is None,outer is None)
                    if inner:
                        self.assertEqual(prefix(*outer,1,base),(base-1,))
                        self.assertEqual(outer[0]//base%base**inner[1],inner[0])

    def test_critical_center_embedding_uses_both_domain_inequalities(self):
        for base in (6,122,140):
            record=critical_head_constants(base);pattern=record['pattern'];length=len(pattern)
            for center in range(base):
                inner=critical(center,1,base)
                if inner is None:continue
                actual=q(*pad(pattern,center,1,base),base)
                self.assertEqual(prefix(*actual,length,base),tuple(pattern))
                self.assertEqual(actual[0]//base**length%base**2,inner[0])

    def test_critical_complement_is_P_value_minus_overflow(self):
        for base in (6,12,122):
            for center in range(base**2):
                f=critical(center,2,base)
                if f is None:continue
                x=base**2-1-center
                first=x+reverse(x,2,base)+1
                p=first+reverse(first,2,base)
                self.assertLess(first,base**2)
                self.assertGreaterEqual(p,base**2)
                self.assertEqual(base**3-1-f[0],p-base**2)

    def test_base_122_cap_survivor_eventually_fails(self):
        witness=failure_witness(122,23,2)
        self.assertEqual(witness['successful_maps'],1236)
        self.assertFalse(witness['cap_reached'])


if __name__=='__main__':unittest.main()
