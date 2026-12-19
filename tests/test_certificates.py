"""Exercise symbolic closure and future-palindrome rejection exactly."""

from copy import deepcopy
from fractions import Fraction
import json
import unittest

from lychrelf.certificates import verify_affine_family
from lychrelf.core import digits_from_int, int_from_digits, is_palindrome, reverse_add
from lychrelf.examples import KNOWN_EXAMPLES, parse_seed
from lychrelf.patterns import find_affine_cycle


def binary_proposal():
    state = digits_from_int(22, 2)
    states = [state]
    for _ in range(100):
        state = reverse_add(state, 2).result
        states.append(state)
    return find_affine_cycle(states)


def expanded(phase, parameter):
    most_first = tuple(digit for digit, length, growth in zip(
        phase["digits_most_first"], phase["initial_lengths"], phase["growth_per_cycle"])
        for _ in range(length + growth * parameter))
    return most_first[::-1]


def evaluated(terms, q):
    return sum((Fraction(term["coefficient"]) * q**term["power"]
                for term in terms), Fraction(0))


class CertificateTests(unittest.TestCase):
    def test_inferred_binary_22_family_has_exact_certificate(self):
        proposal = binary_proposal()
        self.assertIsNotNone(proposal)
        certificate = verify_affine_family(2, proposal["phases"])
        self.assertEqual(certificate["status"], "verified_symbolic_family")
        self.assertEqual(certificate["method"], "exact_rational_polynomial_identity")
        self.assertFalse(certificate["seed_prefix_verified"])
        self.assertFalse(certificate["formal_proof_kernel"])
        self.assertTrue(all(check["transition_verified"]
                            for check in certificate["phase_checks"]))
        self.assertEqual(json.loads(json.dumps(certificate)), certificate)

    def test_polynomials_agree_with_independent_digit_engine(self):
        phases = binary_proposal()["phases"]
        certificate = verify_affine_family(2, phases)
        for parameter in range(6):
            for phase, check in zip(phases, certificate["phase_checks"]):
                with self.subTest(parameter=parameter, phase=check["phase"]):
                    digits = expanded(phase, parameter)
                    value = int_from_digits(digits, 2)
                    reverse_value = 0
                    for digit in digits:
                        reverse_value = reverse_value * 2 + digit
                    self.assertEqual(evaluated(check["polynomial"], 2**parameter), value)
                    self.assertEqual(evaluated(check["reverse_polynomial"], 2**parameter),
                                     reverse_value)
                    self.assertEqual(evaluated(check["successor_polynomial"], 2**parameter),
                                     int_from_digits(reverse_add(digits, 2).result, 2))

    def test_published_families_in_four_other_bases(self):
        for base, example in KNOWN_EXAMPLES.items():
            with self.subTest(base=base):
                state = digits_from_int(parse_seed(example["digits"], base), base)
                states = [state]
                for _ in range(72):
                    state = reverse_add(state, base).result
                    states.append(state)
                proposal = find_affine_cycle(states)
                self.assertIsNotNone(proposal)
                self.assertEqual(proposal["period"], example["expected_period"])
                certificate = verify_affine_family(base, proposal["phases"])
                self.assertEqual(certificate["status"], "verified_symbolic_family")
                for parameter in (0, 1, 3):
                    for phase, check in zip(proposal["phases"], certificate["phase_checks"]):
                        digits = expanded(phase, parameter)
                        self.assertEqual(evaluated(check["polynomial"], base**parameter),
                                         int_from_digits(digits, base))
                        self.assertEqual(
                            evaluated(check["successor_polynomial"], base**parameter),
                            int_from_digits(reverse_add(digits, base).result, base))

    def test_corrupted_growth_fails_identity(self):
        phases = deepcopy(binary_proposal()["phases"])
        phases[0]["growth_per_cycle"][0] += 1
        certificate = verify_affine_family(2, phases)
        self.assertEqual(certificate["status"], "not_verified")
        self.assertEqual(certificate["reason"], "reverse_add_polynomial_identity_failed")
        self.assertTrue(certificate["phase_checks"][0]["transition_difference"])

    def test_decimal_89_never_receives_a_family_claim(self):
        state = digits_from_int(89, 10)
        states = [state]
        for _ in range(30):
            if is_palindrome(state):
                break
            state = reverse_add(state, 10).result
            states.append(state)
        self.assertTrue(is_palindrome(states[-1]))
        self.assertIsNone(find_affine_cycle(states))
        self.assertEqual(verify_affine_family(10, [
            {"digits_most_first": [8, 9], "initial_lengths": [1, 1],
             "growth_per_cycle": [1, 0]}
        ])["status"], "not_verified")

    def test_future_palindrome_is_rejected_despite_initial_nonpalindrome(self):
        phase = {"digits_most_first": [1, 0, 1], "initial_lengths": [1, 1, 8],
                 "growth_per_cycle": [1, 0, 0]}
        self.assertTrue(all(not is_palindrome(expanded(phase, m)) for m in range(7)))
        self.assertTrue(is_palindrome(expanded(phase, 7)))
        certificate = verify_affine_family(2, [phase])
        self.assertEqual(certificate["status"], "not_verified")
        self.assertEqual(certificate["reason"], "phase_can_be_palindrome")
        self.assertEqual(certificate["palindromic_parameter"], 7)

    def test_nonpalindrome_reasons_cover_all_affine_cases(self):
        cases = [
            ([1, 0], [1, 1], [1, 0], "asymmetric_run_digits"),
            ([1, 0, 1], [1, 1, 2], [1, 0, 1],
             "unequal_mirror_lengths_for_every_parameter"),
            ([1, 0, 1], [1, 1, 2], [2, 0, 0],
             "mirror_length_root_outside_nonnegative_integers"),
            ([1, 0, 1], [2, 1, 1], [1, 0, 0],
             "mirror_length_root_outside_nonnegative_integers"),
            ([1, 0, 1, 0, 1], [1, 1, 1, 3, 2], [1, 1, 0, 0, 0],
             "inconsistent_mirror_length_roots"),
        ]
        for digits, lengths, growth, reason in cases:
            with self.subTest(reason=reason, lengths=lengths):
                phase = {"digits_most_first": digits, "initial_lengths": lengths,
                         "growth_per_cycle": growth}
                certificate = verify_affine_family(2, [phase])
                evidence = certificate["phase_checks"][0]["nonpalindrome"]
                self.assertTrue(evidence["verified"])
                self.assertEqual(evidence["reason"], reason)
                self.assertEqual(certificate["status"], "not_verified")

    def test_identically_palindromic_family_is_rejected(self):
        certificate = verify_affine_family(2, [
            {"digits_most_first": [1, 0, 1], "initial_lengths": [1, 1, 1],
             "growth_per_cycle": [1, 0, 1]}
        ])
        self.assertEqual(certificate["reason"], "phase_can_be_palindrome")
        self.assertEqual(certificate["palindromic_parameter"], 0)

    def test_exact_rational_coefficients_in_decimal(self):
        phase = {"digits_most_first": [1, 0, 2], "initial_lengths": [1, 1, 1],
                 "growth_per_cycle": [1, 0, 0]}
        certificate = verify_affine_family(10, [phase])
        check = certificate["phase_checks"][0]
        self.assertTrue(any("/" in term["coefficient"] for term in check["polynomial"]))
        for parameter in range(4):
            digits = expanded(phase, parameter)
            self.assertEqual(evaluated(check["polynomial"], 10**parameter),
                             int_from_digits(digits, 10))
            self.assertEqual(evaluated(check["reverse_polynomial"], 10**parameter),
                             int_from_digits(digits[::-1], 10))

    def test_malformed_inputs_are_not_verified(self):
        valid = {"digits_most_first": [1, 0], "initial_lengths": [1, 1],
                 "growth_per_cycle": [1, 0]}
        cases = [(True, [valid]), (1, [valid]), (2.0, [valid]),
                 (2, None), (2, []), (2, (valid,)), (2, [None]), (2, [{}])]
        changes = [
            {"digits_most_first": []}, {"digits_most_first": [True, 0]},
            {"digits_most_first": [2, 0]}, {"digits_most_first": [-1, 0]},
            {"digits_most_first": [0, 1]}, {"digits_most_first": [1, 1]},
            {"digits_most_first": (1, 0)}, {"initial_lengths": [0, 1]},
            {"initial_lengths": [True, 1]}, {"initial_lengths": [1.0, 1]},
            {"initial_lengths": [1]}, {"growth_per_cycle": [-1, 0]},
            {"growth_per_cycle": [True, 0]}, {"growth_per_cycle": [1.0, 0]},
            {"growth_per_cycle": [0, 0]}, {"phase": True}, {"phase": 1},
        ]
        cases.extend((2, [{**valid, **change}]) for change in changes)
        for base, phases in cases:
            with self.subTest(base=base, phases=phases):
                certificate = verify_affine_family(base, phases)
                self.assertEqual(certificate["status"], "not_verified")
                self.assertTrue(certificate["reason"])
                json.dumps(certificate)


if __name__ == "__main__":
    unittest.main()
