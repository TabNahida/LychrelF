"""Exact image membership, auxiliary persistence, and scope rejection controls."""
import copy
import gzip
import json
from pathlib import Path
import unittest
from lychrelf.auxiliary_image_restrictions import all_prefix_states, center, accepted_radial_codes
from scripts.validate_auxiliary_image_restrictions import (
    verify_image_report, verify_obstruction_report, reverse_literal,
)
ROOT=Path(__file__).resolve().parents[1]


class AuxiliaryImageRestrictionsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report=json.loads((ROOT/'results/auxiliary_image_restrictions.json').read_text())
        cls.graph=json.loads(gzip.decompress((ROOT/cls.report['residual_dfa_artifact']).read_bytes()))
        cls.obstruction=json.loads((ROOT/'results/quaternary_auxiliary_embedding_obstruction.json').read_text())

    def test_independent_image_reconstruction(self):
        result=verify_image_report(self.report,self.graph)
        self.assertEqual(result['states_rebuilt'],793)
        self.assertEqual(result['complete_symbol_transitions_rebuilt'],29341)
        self.assertEqual(result['literal_controls']['all_radial_targets_replayed'],29129)
        self.assertFalse(result['imports_producer_arithmetic'])

    def test_complete_inductive_obstruction_certificate(self):
        result=verify_obstruction_report(self.obstruction)
        self.assertTrue(result['all_period_inductive_class_closure_verified'])
        self.assertEqual(result['classes_rebuilt'],5)

    def test_radial_membership_does_not_require_canonical_split_to_be_image(self):
        states=all_prefix_states(4,(2,))
        self.assertTrue(any(center(4,q,None) for q in states))
        literal_images=[]
        for c in range(4):
            first=2*c
            if first<4:literal_images.append(2*first+1)
        self.assertIn(5,literal_images)  # The actual output 11 has pair sum two.
        self.assertNotIn(2,literal_images)  # The canonical radial split is 02.

    def test_padding_fixed_point_includes_both_parities_and_empty_rejection(self):
        initial=all_prefix_states(19,(16,23,9))
        self.assertEqual(all_prefix_states(19,(16,23,9),initial),initial)
        self.assertFalse(any(center(19,q,None) for q in initial))
        self.assertEqual([d for d in range(19) if any(center(19,q,d) for q in initial)],[1])

    def test_accepted_only_generator_respects_exact_counts(self):
        self.assertEqual(list(accepted_radial_codes(self.graph,0)),[])
        self.assertEqual(list(accepted_radial_codes(self.graph,1)),[1])
        values=list(accepted_radial_codes(self.graph,7))
        self.assertEqual(len(values),len(set(values)))
        self.assertEqual(len(values),4114)

    def test_base4_all_ones_actual_nonempty_infinite_family(self):
        for width in (1,2,3,8,17,129):
            value=(4**width-1)//3
            first=value+reverse_literal(value,width,4)
            self.assertLess(first,4**width)
            self.assertEqual(first+reverse_literal(first,width,4)+1,(4**(width+1)-1)//3)
            self.assertEqual(reverse_literal(value,width,4),value)

    def test_corrupted_dfa_transition_rejected(self):
        graph=copy.deepcopy(self.graph)
        graph['transitions'][0][0]=(graph['transitions'][0][0]+1)%793
        with self.assertRaises(AssertionError):verify_image_report(self.report,graph)

    def test_inflated_exact_count_rejected(self):
        report=copy.deepcopy(self.report)
        report['residual_counts'][9]['accepted']+=1
        with self.assertRaises(AssertionError):verify_image_report(report,self.graph)

    def test_omitted_local_carry_edge_rejected(self):
        record=copy.deepcopy(self.obstruction)
        record['local_class_certificates'][0]['complete_edges'].pop()
        with self.assertRaises(AssertionError):verify_obstruction_report(record)

    def test_unrelated_architectures_and_ordinary_nonexistence_cannot_be_excluded(self):
        for name in ('ordinary_lychrel_nonexistence_asserted','aperiodic_or_moving_head_architectures_excluded',
                     'finite_period_controls_used_as_universal_proof'):
            with self.subTest(name=name):
                record=copy.deepcopy(self.obstruction);record[name]=True
                with self.assertRaises(AssertionError):verify_obstruction_report(record)

    def test_auxiliary_orbit_cannot_be_reported_as_ordinary_existence(self):
        report=copy.deepcopy(self.report)
        report['ordinary_lychrel_existence_asserted']=True
        with self.assertRaises(AssertionError):verify_image_report(report,self.graph)


if __name__=='__main__':unittest.main()
