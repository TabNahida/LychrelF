"""Proof-contract mutations for arithmetic classification and finite buffers."""
from copy import deepcopy
import unittest
from lychrelf.stationary_arithmetic_classification import build_certificate, construct_buffer, positive_base
from scripts.validate_stationary_arithmetic_classification import (
    norm, validate, verify_live, verify_even, verify_exceptional, verify_buffer_record, verify_progressions)


class StationaryArithmeticClassificationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate=norm(build_certificate())

    def test_independent_unbounded_and_finite_evidence(self):
        result=validate(self.certificate,controls=True)
        self.assertEqual(result['symbolic_verification']['live_state_classification']['complete_inward_bit_cells'],128)
        self.assertEqual(result['symbolic_verification']['even_edge_existence']['integer_rounding_cuts_checked'],201)
        self.assertFalse(result['symbolic_verification']['modular_identities']['finite_parameter_cutoff_used'])
        self.assertEqual(len(result['fixed_graphs']),95)

    def test_missing_inward_bit_case_rejected(self):
        rows=deepcopy(self.certificate['live_state_cells']);rows.pop()
        with self.assertRaises(AssertionError):verify_live(rows)

    def test_incorrect_live_range_rejected(self):
        rows=deepcopy(self.certificate['live_state_cells'])
        row=next(r for r in rows if 'goals' in r)
        row['goals']['source_upper'][2]+=1
        with self.assertRaises(AssertionError):verify_live(rows)

    def test_false_infeasibility_witness_rejected(self):
        rows=deepcopy(self.certificate['live_state_cells'])
        row=next(r for r in rows if 'infeasible' in r)
        row['infeasible'][0][1]+=1
        with self.assertRaises(AssertionError):verify_live(rows)

    def test_invalid_integer_rounding_rejected(self):
        rows=deepcopy(self.certificate['even_transition_cells'])
        row=next(r for r in rows if r['integer_cuts'])
        row['integer_cuts'][0]['result'][2]+=1
        with self.assertRaises(AssertionError):verify_even(rows)

    def test_missing_noncritical_goal_rejected(self):
        rows=deepcopy(self.certificate['even_transition_cells'])
        row=next(r for r in rows if 'goals' in r)
        del row['goals']['input_noncritical']
        with self.assertRaises(AssertionError):verify_even(rows)

    def test_odd_trap_target_mutation_rejected(self):
        rows=deepcopy(self.certificate['exceptional_edges'])
        row=next(r for r in rows if r['parity']==1 and r['class']=='E')
        row['target_flags'][1]=1
        with self.assertRaises(AssertionError):verify_exceptional(rows)

    def test_wrong_modular_shortcut_rejected(self):
        row=deepcopy(self.certificate['finite_positive_buffers'][0])
        edge=next(e for e in row['root_cycle'] if e['skipped_residue'] is not None)
        edge['skipped_residue']+=1
        with self.assertRaises(AssertionError):verify_buffer_record(row)

    def test_missing_incorrect_phase_edge_rejected(self):
        row=deepcopy(self.certificate['finite_positive_buffers'][0]);graph=row['buffer_graph']
        del graph['edges'][graph['incorrect_output_edges'][0]]
        with self.assertRaises(AssertionError):verify_buffer_record(row)

    def test_false_progression_divisor_rejected(self):
        rows=deepcopy(self.certificate['sufficient_progressions'])
        rows[1]['divisor_of_classification_modulus']=29
        with self.assertRaises(AssertionError):verify_progressions(rows)

    def test_unjustified_scope_claims_rejected(self):
        for key in ('all_plateau_mechanisms_classified','one_fixed_finite_seed_infinite_survival_asserted',
                    'ordinary_lychrel_existence_asserted'):
            data=deepcopy(self.certificate);data[key]=True
            with self.assertRaises(AssertionError):validate(data,controls=False)

    def test_negative_bases_and_boundary(self):
        for base in (2,3,5,6,8,19,25,29,35):
            self.assertFalse(positive_base(base))
            with self.assertRaises(ValueError):construct_buffer(base)
        for base in (4,10,12,18,42,56,60,72,74):self.assertTrue(positive_base(base))
        for base in (True,1,4.0):
            with self.assertRaises(ValueError):positive_base(base)

    def test_new_infinite_progressions_finite_members(self):
        for base in (136,198,104,190):
            self.assertTrue(positive_base(base))
            result=verify_buffer_record(norm(construct_buffer(base)))
            self.assertEqual(result['prefix_pairs_lost_per_map'],1)


if __name__=='__main__':
    unittest.main()
