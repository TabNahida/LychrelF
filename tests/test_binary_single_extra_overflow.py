"""Proof-seed corruption checks and bounded arithmetic cross-checks."""

from copy import deepcopy
import unittest

from scripts.certify_binary_single_extra_overflow import (
    check_compulsory_bound, check_inverse_lemma, check_word_formulas,
    complete_pair_predecessors, compose, produce_seed, verify_seed,
)


class BinarySingleExtraOverflowTests(unittest.TestCase):
    def test_all_parameter_seed_and_corruption_rejection(self):
        seed = produce_seed()
        self.assertEqual(verify_seed(seed)["pulse_edges_k2_k3"], [42, 44])
        for key in ("A", "D", "DA2", "DA3"):
            bad = deepcopy(seed)
            bad[key].pop()
            with self.assertRaises(AssertionError):
                verify_seed(bad)
        bad = deepcopy(seed)
        bad["pulse_cyclic_indices"][0].append(0)
        with self.assertRaises(AssertionError):
            verify_seed(bad)

    def test_alternating_positive_control_is_not_excluded(self):
        seed = produce_seed()
        a = set(seed["A"])
        # Ordinary alternating pairs have real recurrent states. The
        # exclusion needs D and does not reject this valid positive control.
        self.assertIn((1, 1), a)  # (0, 5) -> (0, 5)
        self.assertIn((9, 9), a)  # (4, 5) -> (4, 5)
        self.assertIn((1, 1), compose(a, a))

    def test_complete_inverse_sets_and_boundary(self):
        self.assertEqual(check_inverse_lemma(8)["complete_predecessor_sets"], 20)
        bad = complete_pair_predecessors(4, (2, 10))
        good = complete_pair_predecessors(4, (10, 11))
        self.assertEqual(bad, {(0, 10), (4, 8)})
        self.assertEqual(good, {(0, 11), (4, 9), (8, 10), (12, 8)})

    def test_compulsory_bound_and_exact_word_values(self):
        self.assertEqual(check_compulsory_bound(6)["complete_step_checks"], 2728)
        self.assertEqual(check_word_formulas(24)["exponents_checked"], [3, 24])


if __name__ == "__main__":
    unittest.main()
