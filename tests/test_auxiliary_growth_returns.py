"""Check the center boundary, temporal merger, and constructive long returns."""
import unittest
from itertools import product
from lychrelf.auxiliary_growth_returns import (
    S,T,q,construct,prefix,decode,preimage_certificate,block_constants,longer_return_examples,
)


class AuxiliaryGrowthReturnsTests(unittest.TestCase):
    def test_complete_preimage_table_has_seven_impossible_outputs(self):
        record=preimage_certificate()
        rows=record['source_width_at_least_six']
        self.assertEqual(sum(bool(r['paths']) for r in rows),1)
        source={tuple(p['input_prefix']) for r in rows for p in r['paths']}
        self.assertEqual(source,set(T))
        self.assertFalse(record['unclosed_paths_used_as_sufficiency'])

    def test_five_digit_center_exception_has_no_T_output(self):
        checked=0
        for code in range(37**2*19):
            result=q(*decode(code,5))
            if result is not None:
                self.assertNotIn(prefix(*result,3),T)
            checked+=1
        self.assertEqual(checked,26011)

    def test_zero_and_nine_branches_have_different_center_boundaries(self):
        rows=block_constants()
        self.assertEqual(len(rows),8)
        for row in rows:
            expected=int(row['input_prefix'][-1]==9)
            self.assertEqual(row['low_carry'],expected)
            self.assertEqual(row['high_remainder'],1-expected)

    def test_zero_low_digit_prevents_shifted_continuation(self):
        # A borrow at the low boundary must invalidate the shifted map.
        witnessed=False
        for width in (1,2,3):
            power=19**width
            for center in range(power):
                z=q(center,width)
                if z is not None and z[0]%19==0:
                    witnessed=True
                    self.assertIsNone(q(z[0]+power-1,z[1]))
        self.assertTrue(witnessed)

    def test_shifted_continuation_merges_without_assuming_shift_domain(self):
        successful=failed=0
        for center in range(19**2):
            z=q(center,2)
            if z is None:continue
            f=(z[0]+19**2-1,z[1]);following=q(*f)
            if following is None:failed+=1
            else:
                successful+=1
                self.assertEqual(following,q(*z))
        self.assertGreater(successful,100)
        self.assertGreater(failed,0)

    def test_all_eight_initial_branches_share_later_inner_trajectory(self):
        checked=0
        for center,pattern in product(range(19**2),T):
            outer=construct(pattern,center,2);inner=(center,2)
            for step in range(1,13):
                outer=q(*outer)
                inner=q(*inner) if inner is not None else None
                if outer is None:break
                if step>=2 and prefix(*outer,3)==S:
                    self.assertIsNotNone(inner)
                    self.assertEqual(outer[0]//19**3%19**inner[1],inner[0])
                    checked+=1
        self.assertGreater(checked,1000)

    def test_longer_returns_exist_and_factor(self):
        examples=longer_return_examples()
        self.assertEqual([r['blocks'] for r in examples],[2,3])
        for record in examples:
            self.assertEqual(len(record['six_map_factorization']),record['blocks'])
            self.assertTrue(all(r['residual_width']==record['source_width'] for r in record['six_map_factorization']))

    def test_short_sources_cannot_gain_an_S_prefix_late(self):
        for width in range(5):
            count=37**(width//2)*(19 if width%2 else 1)
            for code in range(count):
                state=decode(code,width)
                for _ in range(30):
                    state=q(*state)
                    if state is None:break
                    if state[1]>=6:self.assertNotEqual(prefix(*state,3),S)


if __name__=='__main__':unittest.main()
