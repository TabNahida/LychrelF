"""Boundary, split-independence, and exact finite-growth regression checks."""
from itertools import product
import random
import unittest

from lychrelf.nineteen_center_padding import (
    HEADS, TAIL, PADDING, auxiliary_step, center_step, plateau, reversal,
    pad, radial_prefix, decode_radial, carry_tables, eight_growth_edges,
)


class NineteenCenterPaddingTests(unittest.TestCase):
    def test_empty_center_maps_are_distinct(self):
        self.assertIsNone(plateau(0,0))
        self.assertEqual(auxiliary_step(0,0),(1,1))
        self.assertEqual(center_step(0,0),(17,1))

    def test_reversal_retains_leading_zero_width(self):
        self.assertEqual(reversal(1,1),1)
        self.assertEqual(reversal(1,3),361)
        self.assertEqual(reversal(361,3),1)
        self.assertEqual(reversal(0,0),0)

    def test_invalid_words_are_rejected_before_arithmetic(self):
        for operation in (reversal,plateau,auxiliary_step,center_step):
            for value,width in ((-1,2),(19,1),(1,0),(0,-1),(True,1),(0,False),(0,1.5)):
                with self.subTest(operation=operation.__name__,value=value,width=width):
                    with self.assertRaises(ValueError):
                        operation(value,width)

    def test_invalid_radial_inputs_are_rejected(self):
        for pattern in ((-1,),(37,),(True,)):
            with self.assertRaises(ValueError):
                pad(pattern,0,0)
        for code,width in ((37,2),(-1,0),(1,0),(0,-1),(True,2)):
            with self.assertRaises(ValueError):
                decode_radial(code,width)
        with self.assertRaises(ValueError):
            radial_prefix(0,3,2)

    def test_all_tail_count_boundary_identity_at_both_branches(self):
        for phase,k,width in product(range(2),(1,2,7,41),(0,1,2,7)):
            for center in {0,19**width-1}:
                source=pad(HEADS[phase]+TAIL*k,center,width)
                output,out_width=plateau(*source)
                e,h=divmod(center+reversal(center,width)+1,19**width)
                self.assertEqual(radial_prefix(output,out_width,17+3*k),
                                 HEADS[1-phase]+TAIL*(k-1)+(20,13,26+e))
                self.assertEqual(output//19**(17+3*k) % 19**(width+1),
                                 h+reversal(h,width)+(16+e)*19**width)

    def test_exterior_split_changes_source_but_not_first_output(self):
        rng=random.Random(913)
        for phase,k in product(range(2),(1,5)):
            pattern=HEADS[phase]+TAIL*k
            canonical=pad(pattern,145,3)
            alternative=pad(pattern,145,3,rng)
            self.assertNotEqual(canonical,alternative)
            self.assertEqual(plateau(*canonical),plateau(*alternative))

    def test_all_two_digit_centers_complement_domains_match(self):
        for width in (0,1,2):
            power=19**width
            for center in range(power):
                q=auxiliary_step(center,width)
                g=center_step(power-1-center,width)
                self.assertEqual(q is None,g is None)
                if q is not None:
                    self.assertEqual(q,(19*power-1-g[0],width+1))

    def test_Q_padding_does_not_require_inner_domain(self):
        self.assertIsNone(auxiliary_step(18,1))
        output,width=auxiliary_step(*pad(PADDING,18,1))
        self.assertEqual(radial_prefix(output,width,3),(16,23,10))
        self.assertEqual(output//19**3 % 19**2,54)

    def test_Q_padding_transports_the_exact_center_when_defined(self):
        for width in range(4):
            for center in (0,1) if width else (0,):
                q=auxiliary_step(center,width)
                for k in (1,2,5):
                    output,out_width=auxiliary_step(*pad(PADDING*k,center,width))
                    self.assertEqual(radial_prefix(output,out_width,3*k),PADDING*k)
                    self.assertEqual((output//19**(3*k) % 19**(width+1),width+1),q)

    def test_returning_carries_include_nonfinal_and_final_tail(self):
        tables=carry_tables()
        repeats=tables['returning_block_computations']
        self.assertEqual(repeats['U_tail']['initial_carry'],repeats['U_tail']['final_carry'])
        self.assertEqual(repeats['V_repeated_tail']['initial_carry'],repeats['V_repeated_tail']['final_carry'])
        self.assertEqual(repeats['D_repeated_tail']['digits'],[3,9,18])
        self.assertEqual(repeats['D_final_tail']['digits'],[3,9,17])
        self.assertEqual([row['D_head_addition']['final_carry'] for row in tables['heads']],[1,0])

    def test_eight_growth_edges_transport_arbitrarily_many_padding_blocks(self):
        for row in eight_growth_edges():
            source=row['Q_source_radial']
            for k in (0,1,3,9):
                state=pad(PADDING*k+source,0,0)
                for _ in range(6):
                    state=auxiliary_step(*state)
                    self.assertIsNotNone(state)
                self.assertEqual(radial_prefix(*state,3*(k+2)),
                                 PADDING*(k+1)+tuple(row['Q_target_residual_radial']))

    def test_eight_growth_edges_do_not_close_a_cycle(self):
        edges=eight_growth_edges()
        sources={tuple(row['Q_source_radial']) for row in edges}
        self.assertEqual(len(sources),8)
        self.assertNotIn((10,24,17),sources)

    def test_actual_Q_steps_satisfy_parity_dependent_modular_formulas(self):
        rng=random.Random(741)
        checked=0
        for _ in range(1000):
            width=rng.randrange(1,10); center=rng.randrange(19**width)
            result=auxiliary_step(center,width)
            if result is None:
                continue
            checked+=1
            self.assertEqual(result[0]%18,(4*center+1)%18)
            multiplier=4 if width%2 else 40
            self.assertEqual(result[0]%360,(multiplier*center+1)%360)
        self.assertGreater(checked,300)


if __name__=='__main__':
    unittest.main()
