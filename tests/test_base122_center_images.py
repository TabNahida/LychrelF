"""Exercise exact inverse closure, constructive witnesses, and scope checks."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.base122_center_images import (
    HALF, BLOCK, accepts, complement_state, completions, frontier,
    inverse_edges, preimage, radial, realize, step, transitions, twisted, walk)
from scripts.validate_base122_center_images import (
    exhaustive_image_controls, rows, verify)

ROOT=Path(__file__).resolve().parents[1]


class Base122CenterImagesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=json.loads(gzip.decompress((ROOT/'results/base122_center_images_certificate.json.gz').read_bytes()))

    def test_exact_prefix_frontiers(self):
        self.assertEqual(walk(frozenset((None,)),HALF),frontier(112))
        self.assertEqual(walk(frozenset((None,)),BLOCK),frontier())
        self.assertEqual(walk(frontier(),HALF),frontier(112))

    def test_independent_inverse_columns(self):
        for q in frontier()|frontier(112):
            for s in range(243):
                self.assertEqual(transitions(q,s),rows(q)[s])

    def test_complement_transport_and_closure(self):
        for q in frontier()|frontier(112):
            for s in range(243):
                self.assertEqual(frozenset(complement_state(r) for r in transitions(q,s)),
                                 transitions(complement_state(q),242-s))
            for m in (None,*range(122)):
                self.assertEqual(bool(completions(q,m)),
                                 bool(completions(complement_state(q),None if m is None else 121-m)))

    def test_short_literal_image_converse(self):
        self.assertEqual(exhaustive_image_controls(3),30012)

    def test_preimages_for_both_half_block_parities(self):
        for pairs,mid in (((),None),((),112),((199,),None),((197,150,144,186,226,188),None)):
            for k in range(1,5):
                witness=preimage(pairs,mid,k)
                self.assertEqual(witness is not None,accepts(pairs,mid))
                if witness is not None:
                    self.assertEqual(witness[1],2*len(pairs)+(mid is not None)+8*k-1)
                    self.assertEqual(radial(*step(*witness)),twisted(pairs,mid,k))

    def test_image_membership_does_not_prove_persistence(self):
        self.assertTrue(accepts(()))
        self.assertFalse(accepts((),residual=False))
        state=(0,0);count=0
        while (following:=step(*state)) is not None:
            state=following;count+=1
        self.assertEqual(count,4)

    def test_real_return_edge_cannot_belong_to_any_return_cycle(self):
        source=(138,171,6,178,49,227)
        target=(197,150,144,186,226,188)
        state=realize(source)
        for _ in range(8):
            state=step(*state)
            self.assertIsNotNone(state)
        self.assertEqual(radial(*state),twisted(target,None))
        self.assertFalse(accepts(source))
        self.assertTrue(accepts(target))

    def test_saved_finite_witnesses_and_scope(self):
        result=verify(self.data,False,False)
        self.assertEqual(result['finite_center_witnesses_replayed'],246)
        for key in ('ordinary_lychrel_existence_asserted','every_accepted_center_persists_asserted'):
            bad=deepcopy(self.data);bad[key]=True
            with self.assertRaises(AssertionError):verify(bad,False,False)

    def test_altered_frontier_and_center_witness_rejected(self):
        bad=deepcopy(self.data);bad['residual_frontier'].pop()
        with self.assertRaises(AssertionError):verify(bad,False,False)
        bad=deepcopy(self.data);bad['controls'][0]['witnesses'][0]['preimage'][0]=0
        with self.assertRaises(AssertionError):verify(bad,False,False)

    def test_invalid_radial_words(self):
        with self.assertRaises(ValueError):accepts((243,))
        with self.assertRaises(ValueError):accepts((),122)
        with self.assertRaises(ValueError):preimage((),half_blocks=0)


if __name__=='__main__':unittest.main()
