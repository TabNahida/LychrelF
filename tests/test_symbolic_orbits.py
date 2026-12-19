"""Verify direct symbolic discovery, universal domains, and rejection paths."""

from copy import deepcopy
from fractions import Fraction
import json
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from lychrelf.certificates import verify_affine_family
from lychrelf.core import int_from_digits, is_palindrome, reverse_add
from lychrelf.powers import power_of_two_phases, power_of_two_seed
from lychrelf.proofs import certify_seed
from lychrelf.symbolic_orbits import _parameter_shift, explore_affine_orbit


def expanded(phase, parameter):
    return tuple(digit for digit, initial, growth in zip(
        phase["digits_most_first"], phase["initial_lengths"], phase["growth_per_cycle"])
        for _ in range(initial + parameter * growth))[::-1]


def evaluated(terms, q):
    return sum((Fraction(term["coefficient"]) * q**term["power"] for term in terms),
               Fraction(0))


class SymbolicOrbitTests(unittest.TestCase):
    def test_one_initial_template_recovers_power_of_two_cycles(self):
        for base in (2, 4, 8, 16, 32):
            with self.subTest(base=base):
                initial = power_of_two_phases(base)[0]
                unchanged = deepcopy(initial)
                period = 2 * (base.bit_length() - 1) + 2
                report = explore_affine_orbit(base, initial, max_steps=period)
                self.assertEqual(initial, unchanged)
                self.assertEqual(report["status"], "verified_symbolic_orbit")
                self.assertTrue(report["starting_template_verified"])
                self.assertFalse(report["seed_prefix_verified"])
                self.assertFalse(report["formal_proof_kernel"])
                self.assertEqual(report["proposal"]["period"], period)
                self.assertEqual(report["proposal"]["start_step"], 0)
                self.assertEqual(report["parameter_stride"], 1)
                self.assertEqual(report["steps_verified"], period)
                self.assertEqual(report["symbolic_prefix"], [])
                self.assertEqual(len(report["symbolic_phases"]), period + 1)
                self.assertEqual(len(report["phase_checks"]), period + 1)
                self.assertEqual(report["cycle_certificate"]["status"], "verified_symbolic_family")
                self.assertEqual(report["cycle_certificate"]["scope"], "affine_family_only")
                self.assertEqual(verify_affine_family(base, report["proposal"]["phases"]),
                                 report["cycle_certificate"])
                bound = certify_seed(power_of_two_seed(base), base, report["proposal"])
                self.assertEqual(bound["status"], "proved_by_symbolic_family")
                self.assertEqual(json.loads(json.dumps(report)), report)

    def test_exact_edge_and_recurrence_witnesses_at_unsampled_parameters(self):
        report = explore_affine_orbit(8, power_of_two_phases(8)[0])
        phases = report["symbolic_phases"]
        for parameter in (0, 1, 3, 7):
            for index, witness in enumerate(report["transition_checks"]):
                with self.subTest(parameter=parameter, step=index):
                    word = expanded(phases[index], parameter)
                    successor = expanded(phases[index + 1], parameter)
                    self.assertFalse(is_palindrome(word))
                    self.assertEqual(reverse_add(word, 8).result, successor)
                    self.assertTrue(witness["transition_verified"])
                    self.assertEqual(witness["transition_difference"], [])
                    self.assertEqual(evaluated(witness["polynomial"], 8**parameter),
                                     int_from_digits(word, 8))
                    self.assertEqual(evaluated(witness["successor_polynomial"], 8**parameter),
                                     int_from_digits(successor, 8))
                    reverse_value = 0
                    for digit in word:
                        reverse_value = 8 * reverse_value + digit
                    self.assertEqual(evaluated(witness["reverse_polynomial"], 8**parameter),
                                     reverse_value)
            self.assertEqual(expanded(phases[-1], parameter),
                             expanded(phases[0], parameter + 1))

    def test_symbolic_preperiod_is_preserved_and_scalar_binding_is_separate(self):
        initial = {"digits_most_first": [1, 0], "initial_lengths": [5, 3],
                   "growth_per_cycle": [1, 1]}
        report = explore_affine_orbit(2, initial)
        self.assertEqual(report["status"], "verified_symbolic_orbit")
        self.assertEqual(report["proposal"]["start_step"], 2)
        self.assertEqual(report["proposal"]["period"], 4)
        self.assertEqual(len(report["symbolic_prefix"]), 2)
        self.assertEqual(len(report["prefix_transition_checks"]), 2)
        self.assertEqual(report["prefix_transition_checks"][-1]["to_step"], 2)
        self.assertTrue(report["prefix_universal_nonpalindrome_verified"])
        self.assertFalse(report["seed_prefix_verified"])
        for parameter in (0, 3, 8):
            state = expanded(initial, parameter)
            for index, phase in enumerate(report["symbolic_phases"]):
                self.assertEqual(state, expanded(phase, parameter))
                self.assertFalse(is_palindrome(state))
                state = reverse_add(state, 2).result
        seed = int_from_digits(expanded(initial, 0), 2)
        self.assertEqual(certify_seed(seed, 2, report["proposal"])["status"],
                         "proved_by_symbolic_family")
        self.assertEqual(certify_seed(seed + 1, 2, report["proposal"])["status"],
                         "rejected_seed_prefix")

    def test_positive_stride_is_rescaled_before_cycle_certification(self):
        # Deliberately defer the valid first recurrence, so the explorer must
        # handle a real two-cycle shift. All edges still use exact arithmetic.
        original_shift = _parameter_shift

        def skip_unit_shift(earlier, later):
            shift = original_shift(earlier, later)
            return shift if shift is not None and shift > 1 else None

        initial = power_of_two_phases(2)[0]
        with patch("lychrelf.symbolic_orbits._parameter_shift", side_effect=skip_unit_shift):
            report = explore_affine_orbit(2, initial, max_steps=8)
        self.assertEqual(report["status"], "verified_symbolic_orbit")
        self.assertEqual(report["proposal"]["period"], 8)
        self.assertEqual(report["parameter_stride"], 2)
        self.assertEqual(report["recurrence"]["parameter_shift"], 2)
        for raw, rescaled in zip(report["symbolic_phases"], report["proposal"]["phases"]):
            self.assertEqual(rescaled["growth_per_cycle"], [2 * g for g in raw["growth_per_cycle"]])
        # The universal symbolic recurrence covers odd parameters too; the
        # separate cycle certificate itself uses m=2*z.
        for parameter in (0, 1, 5):
            self.assertEqual(expanded(report["symbolic_phases"][-1], parameter),
                             expanded(initial, parameter + 2))
        self.assertEqual(certify_seed(power_of_two_seed(2), 2, report["proposal"])["status"],
                         "proved_by_symbolic_family")

    def test_disappearing_run_stops_instead_of_silently_shifting_domain(self):
        initial = power_of_two_phases(4)[0]
        initial["initial_lengths"] = [u - v for u, v in zip(
            initial["initial_lengths"], initial["growth_per_cycle"])]
        report = explore_affine_orbit(4, initial)
        self.assertEqual(report["status"], "not_verified")
        self.assertEqual(report["reason"], "successor_run_shape_changes_in_samples")
        self.assertEqual(report["failed_step"], 0)
        self.assertEqual(report["steps_verified"], 0)
        samples = report["failed_sample_fit"]["successor_samples"]
        self.assertNotEqual(samples[0]["digits_most_first"], samples[1]["digits_most_first"])
        self.assertEqual(samples[1]["digits_most_first"], samples[2]["digits_most_first"])
        self.assertNotIn("proposal", report)

    def test_negative_successor_growth_is_not_an_infinite_family(self):
        initial = {"digits_most_first": [1, 3], "initial_lengths": [7, 1],
                   "growth_per_cycle": [2, 3]}
        report = explore_affine_orbit(5, initial)
        self.assertEqual(report["reason"], "successor_has_negative_run_growth")
        self.assertEqual(report["status"], "not_verified")

    def test_same_run_shape_does_not_guarantee_affine_lengths(self):
        initial = {"digits_most_first": [1, 2, 1, 2], "initial_lengths": [6, 6, 7, 1],
                   "growth_per_cycle": [4, 2, 0, 0]}
        report = explore_affine_orbit(3, initial)
        self.assertEqual(report["reason"], "successor_lengths_are_not_affine_in_samples")
        self.assertEqual(report["status"], "not_verified")

    def test_reached_palindrome_has_an_exact_edge_but_no_orbit_certificate(self):
        initial = {"digits_most_first": [1, 2], "initial_lengths": [1, 1],
                   "growth_per_cycle": [0, 0]}
        report = explore_affine_orbit(10, initial)
        self.assertEqual(report["status"], "not_verified")
        self.assertEqual(report["reason"], "phase_can_be_palindrome")
        self.assertEqual(report["failed_step"], 1)
        self.assertEqual(report["palindromic_parameter"], 0)
        self.assertEqual(report["steps_verified"], 1)
        self.assertTrue(report["transition_checks"][0]["transition_verified"])
        self.assertEqual(int_from_digits(expanded(report["symbolic_phases"][-1], 0), 10), 33)

    def test_future_palindrome_rejects_a_template_before_sampling(self):
        initial = {"digits_most_first": [1, 0, 1], "initial_lengths": [1, 1, 8],
                   "growth_per_cycle": [1, 0, 0]}
        self.assertTrue(all(not is_palindrome(expanded(initial, m)) for m in range(7)))
        with patch("lychrelf.symbolic_orbits.reverse_add") as sampled_add:
            report = explore_affine_orbit(2, initial)
        sampled_add.assert_not_called()
        self.assertEqual(report["reason"], "phase_can_be_palindrome")
        self.assertEqual(report["palindromic_parameter"], 7)
        self.assertEqual(report["failed_step"], 0)
        self.assertEqual(report["steps_verified"], 0)

    def test_malicious_perfect_samples_cannot_bypass_polynomial_identity(self):
        initial = power_of_two_phases(2)[0]
        # Supply three counterfeit, perfectly affine successor samples. The
        # ordinary fitting code accepts them; the independent identity must not.
        counterfeit = [SimpleNamespace(result=expanded(initial, m)) for m in range(3)]
        with patch("lychrelf.symbolic_orbits.reverse_add", side_effect=counterfeit):
            report = explore_affine_orbit(2, initial)
        self.assertEqual(report["status"], "not_verified")
        self.assertEqual(report["reason"], "reverse_add_polynomial_identity_failed")
        witness = report["transition_checks"][0]
        self.assertTrue(witness["sample_fit"]["fit_verified"])
        self.assertFalse(witness["sample_fit"]["samples_are_a_proof"])
        self.assertFalse(witness["transition_verified"])
        self.assertTrue(witness["transition_difference"])
        self.assertEqual(report["steps_verified"], 0)
        self.assertEqual(len(report["symbolic_phases"]), 1)
        self.assertNotIn("proposal", report)

    def test_failed_independent_cycle_check_cannot_be_promoted(self):
        with patch("lychrelf.symbolic_orbits.verify_affine_family",
                   return_value={"status": "not_verified", "reason": "test rejection"}):
            report = explore_affine_orbit(2, power_of_two_phases(2)[0])
        self.assertEqual(report["status"], "not_verified")
        self.assertEqual(report["reason"], "cycle_recertification_failed")
        self.assertFalse(report["starting_template_verified"])

    def test_step_limit_does_not_claim_infinite_behavior(self):
        for limit in (0, 3):
            with self.subTest(limit=limit):
                report = explore_affine_orbit(2, power_of_two_phases(2)[0], max_steps=limit)
                self.assertEqual(report["status"], "not_verified")
                self.assertEqual(report["reason"], "step_limit_reached")
                self.assertEqual(report["failed_step"], limit)
                self.assertEqual(report["steps_verified"], limit)
                self.assertNotIn("proposal", report)

    def test_shift_requires_every_run_to_agree_including_constant_runs(self):
        earlier = {"digits_most_first": [1, 0, 1, 0], "initial_lengths": [2, 1, 3, 4],
                   "growth_per_cycle": [0, 1, 2, 0]}
        later = {**earlier, "initial_lengths": [2, 3, 7, 4]}
        self.assertEqual(_parameter_shift(earlier, later), 2)
        changes = [
            {"initial_lengths": [3, 3, 7, 4]},  # A constant run changed.
            {"initial_lengths": [2, 3, 6, 4]},  # Fractional shift in one run.
            {"initial_lengths": [2, 3, 9, 4]},  # Inconsistent integer shifts.
            {"initial_lengths": [2, 1, 3, 4]},  # Zero shift.
            {"initial_lengths": [2, 0, 1, 4]},  # Negative shift.
            {"growth_per_cycle": [0, 1, 3, 0]},
            {"digits_most_first": [1, 0, 1]},
        ]
        for change in changes:
            with self.subTest(change=change):
                self.assertIsNone(_parameter_shift(earlier, {**later, **change}))
        constant = {**earlier, "growth_per_cycle": [0, 0, 0, 0]}
        self.assertIsNone(_parameter_shift(constant, constant))

    def test_invalid_inputs_return_reasons_without_mutation(self):
        valid = {"digits_most_first": [1, 0], "initial_lengths": [1, 1],
                 "growth_per_cycle": [1, 0]}
        cases = [(base, valid, 1) for base in (True, 1, 0, -2, 2.0, "2")]
        cases += [(2, value, 1) for value in (None, [], (), {})]
        cases += [(2, valid, limit) for limit in (True, -1, 1.0, "1", None)]
        changes = [
            {"digits_most_first": []}, {"digits_most_first": [True, 0]},
            {"digits_most_first": [2, 0]}, {"digits_most_first": [-1, 0]},
            {"digits_most_first": [0, 1]}, {"digits_most_first": [1, 1]},
            {"digits_most_first": (1, 0)}, {"initial_lengths": [0, 1]},
            {"initial_lengths": [True, 1]}, {"initial_lengths": [1.0, 1]},
            {"initial_lengths": [1]}, {"growth_per_cycle": [-1, 0]},
            {"growth_per_cycle": [True, 0]}, {"growth_per_cycle": [1.0, 0]},
            {"growth_per_cycle": None}, {"phase": True}, {"phase": 1},
        ]
        cases.extend((2, {**valid, **change}, 1) for change in changes)
        for base, initial, limit in cases:
            with self.subTest(base=base, initial=initial, limit=limit):
                unchanged = deepcopy(initial)
                report = explore_affine_orbit(base, initial, limit)
                self.assertEqual(initial, unchanged)
                self.assertEqual(report["status"], "not_verified")
                self.assertTrue(report["reason"].startswith("invalid_"))
                self.assertFalse(report["starting_template_verified"])
                self.assertEqual(report["steps_verified"], 0)
                json.dumps(report)


if __name__ == "__main__":
    unittest.main()
