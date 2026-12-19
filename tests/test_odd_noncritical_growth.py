"""Boundary, corruption, and exact-integer controls for the uniform proof."""
import copy
import random
import unittest
from unittest.mock import patch

from lychrelf.odd_noncritical_growth import integer_witness,symbolic_certificate
from scripts.validate_odd_noncritical_growth import feasible,check_symbolic,rebuild_case


class OddNoncriticalGrowthTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):cls.certificate=symbolic_certificate()

    def test_two_elimination_orders_reconstruct_the_entire_proof(self):
        self.assertEqual(check_symbolic(self.certificate),self.certificate['counts'])

    def test_integer_infeasibility_despite_real_feasibility(self):
        rows=[(0,2,-1),(0,-2,1)]
        self.assertIsNone(integer_witness(rows));self.assertIsNone(feasible(rows))

    def test_no_artificial_upper_bound_on_the_base(self):
        lower=10**50+17
        rows=[(1,0,-lower),(-3,2,-1),(3,-2,1)]
        for solver in (integer_witness,feasible):
            h,k=solver(rows)
            self.assertGreaterEqual(h,lower)
            self.assertEqual(2*k,3*h+1)

    def test_unbounded_negative_parameters_in_generic_solver(self):
        rows=[(-1,0,-10**40),(1,-1,0),(-1,1,0)]
        for solver in (integer_witness,feasible):
            h,k=solver(rows)
            self.assertLessEqual(h,-10**40);self.assertEqual(h,k)

    def test_both_integer_solvers_match_complete_small_boxes(self):
        rng=random.Random(97213)
        for _ in range(100):
            rows=[(1,0,0),(-1,0,12),(0,1,0),(0,-1,12)]
            rows += [(rng.randint(-4,4),rng.randint(-4,4),rng.randint(-15,15)) for _ in range(6)]
            expected=any(all(a*h+b*k+c>=0 for a,b,c in rows) for h in range(13) for k in range(13))
            for solver in (integer_witness,feasible):self.assertEqual(solver(rows) is not None,expected)

    def test_empty_system_is_unbounded_and_feasible(self):
        self.assertIsNotNone(integer_witness([]));self.assertIsNotNone(feasible([]))

    def test_removing_endpoint_restrictions_breaks_invariant(self):
        with patch('lychrelf.odd_noncritical_growth.exceptional_boundary',return_value=[]):
            with self.assertRaises(AssertionError):symbolic_certificate()

    def test_missing_local_carry_case_is_rejected(self):
        data=copy.deepcopy(self.certificate);data['local_case_witnesses'].pop()
        with self.assertRaises(AssertionError):check_symbolic(data)

    def test_duplicate_local_carry_case_is_rejected(self):
        data=copy.deepcopy(self.certificate);data['local_case_witnesses'].append(data['local_case_witnesses'][0])
        with self.assertRaises(AssertionError):check_symbolic(data)

    def test_false_feasible_case_is_rejected(self):
        data=copy.deepcopy(self.certificate)
        row=next(r for r in data['local_case_witnesses'] if r['integer_witness'] is None)
        row['integer_witness']=[2,1]
        with self.assertRaises(AssertionError):check_symbolic(data)

    def test_false_empty_case_is_rejected(self):
        data=copy.deepcopy(self.certificate)
        row=next(r for r in data['local_case_witnesses'] if r['integer_witness'] is not None)
        row['integer_witness']=None
        with self.assertRaises(AssertionError):check_symbolic(data)

    def test_missing_exact_middle_closure_is_rejected(self):
        data=copy.deepcopy(self.certificate);data['empty_central_cases'].pop()
        with self.assertRaises(AssertionError):check_symbolic(data)

    def test_finite_sampling_cannot_replace_the_parameter_proof(self):
        data=copy.deepcopy(self.certificate);data['finite_base_sampling_used_as_proof']=True
        with self.assertRaises(AssertionError):check_symbolic(data)


if __name__=='__main__':unittest.main()
