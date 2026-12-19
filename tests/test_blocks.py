"""Check repeated-block identities and rigorous infinite nonpalindrome tests."""

from copy import deepcopy
from fractions import Fraction
import json
import unittest

from lychrelf.blocks import _nonpalindrome_polynomial, verify_block_family
from lychrelf.certificates import verify_affine_family
from lychrelf.core import digits_from_int, int_from_digits, is_palindrome, reverse_add
from lychrelf.examples import KNOWN_EXAMPLES, parse_seed
from lychrelf.patterns import find_affine_cycle


def segment(word, initial=1, growth=0):
    return {"word": word, "initial_repeats": initial, "growth_per_cycle": growth}


def rle_proposal(seed, base):
    states = [digits_from_int(seed, base)]
    for _ in range(72):
        states.append(reverse_add(states[-1], base).result)
    return find_affine_cycle(states)


def blocks_from_rle(phases):
    return [{"phase": index, "segments": [segment([digit], initial, growth)
            for digit, initial, growth in zip(phase["digits_most_first"],
                                              phase["initial_lengths"],
                                              phase["growth_per_cycle"])]}
            for index, phase in enumerate(phases)]


def expand(phase, parameter):
    most_first = []
    for part in phase["segments"]:
        most_first.extend(part["word"] *
                          (part["initial_repeats"] + parameter * part["growth_per_cycle"]))
    return tuple(reversed(most_first))


def evaluate(terms, q):
    return sum((Fraction(term["coefficient"]) * q**term["power"]
                for term in terms), Fraction(0))


def integer_reversal(digits, base):
    value = 0
    for digit in digits:
        value = value * base + digit
    return value


class BlockCertificateTests(unittest.TestCase):
    def test_single_digit_blocks_reproduce_all_reference_certificates(self):
        examples = [(2, 22)] + [(base, parse_seed(example["digits"], base))
                                for base, example in KNOWN_EXAMPLES.items()]
        for base, seed in examples:
            with self.subTest(base=base):
                proposal = rle_proposal(seed, base)
                phases = blocks_from_rle(proposal["phases"])
                original = verify_affine_family(base, proposal["phases"])
                certificate = verify_block_family(base, phases)
                self.assertEqual(certificate["status"], "verified_symbolic_block_family")
                self.assertEqual(certificate["scope"], "block_family_only")
                self.assertFalse(certificate["seed_prefix_verified"])
                self.assertFalse(certificate["formal_proof_kernel"])
                self.assertEqual(json.loads(json.dumps(certificate)), certificate)
                for old, new in zip(original["phase_checks"], certificate["phase_checks"]):
                    self.assertEqual(new["polynomial"], old["polynomial"])
                    self.assertEqual(new["reverse_polynomial"], old["reverse_polynomial"])
                    self.assertTrue(new["transition_verified"])
                    self.assertTrue(new["nonpalindrome"]["verified"])
                    self.assertEqual(new["transition_difference"], [])
                for parameter in (0, 1, 4):
                    for phase, check in zip(phases, certificate["phase_checks"]):
                        digits = expand(phase, parameter)
                        self.assertEqual(evaluate(check["polynomial"], base**parameter),
                                         int_from_digits(digits, base))
                        self.assertEqual(evaluate(check["reverse_polynomial"], base**parameter),
                                         integer_reversal(digits, base))
                        self.assertEqual(evaluate(check["successor_polynomial"], base**parameter),
                                         int_from_digits(reverse_add(digits, base).result, base))

    def test_multidigit_fixed_words_preserve_a_verified_family(self):
        phases = blocks_from_rle(rle_proposal(22, 2)["phases"])
        saw_multidigit_word = False
        for phase in phases:
            merged = []
            for part in phase["segments"]:
                if not part["growth_per_cycle"]:
                    fixed = part["word"] * part["initial_repeats"]
                    if merged and merged[-1]["growth_per_cycle"] == 0:
                        merged[-1]["word"].extend(fixed)
                    else:
                        merged.append(segment(fixed))
                else:
                    merged.append(part)
            phase["segments"] = merged
            saw_multidigit_word |= any(len(part["word"]) > 1 for part in merged)
        self.assertTrue(saw_multidigit_word)
        self.assertEqual(verify_block_family(2, phases)["status"],
                         "verified_symbolic_block_family")

    def test_growing_multidigit_words_match_independent_numbers(self):
        # An internal block begins with zero, and the last block ends in
        # zero.  Reversal must keep both widths when evaluating the words.
        phase = {"segments": [segment([1, 2], 2, 1),
                               segment([0, 3, 0], 1, 2), segment([4, 0], 1, 1)]}
        certificate = verify_block_family(10, [phase])
        check = certificate["phase_checks"][0]
        self.assertTrue(check["nonpalindrome"]["verified"])
        self.assertEqual(certificate["status"], "not_verified")
        self.assertEqual(certificate["reason"], "reverse_add_polynomial_identity_failed")
        self.assertTrue(any("/" in term["coefficient"] for term in check["polynomial"]))
        for parameter in range(5):
            digits = expand(phase, parameter)
            self.assertFalse(is_palindrome(digits))
            self.assertEqual(evaluate(check["polynomial"], 10**parameter),
                             int_from_digits(digits, 10))
            self.assertEqual(evaluate(check["reverse_polynomial"], 10**parameter),
                             integer_reversal(digits, 10))

    def test_future_palindrome_at_parameter_seven(self):
        phase = {"segments": [segment([1, 2], 1, 1), segment([0]), segment([2, 1], 8)]}
        self.assertTrue(all(not is_palindrome(expand(phase, m)) for m in range(7)))
        self.assertTrue(is_palindrome(expand(phase, 7)))
        certificate = verify_block_family(3, [phase])
        self.assertEqual(certificate["status"], "not_verified")
        self.assertEqual(certificate["reason"], "phase_can_be_palindrome")
        self.assertEqual(certificate["palindromic_parameter"], 7)
        evidence = certificate["phase_checks"][0]["nonpalindrome"]
        self.assertEqual(evidence["evaluations"][-1]["difference"], "0")
        self.assertGreater(evidence["integer_root_bound"], 3**7)

    def test_initial_and_identically_palindromic_phases(self):
        phases = [
            {"segments": [segment([1, 2], 1, 1), segment([0]), segment([2, 1])]},
            {"segments": [segment([1, 2, 1], 1, 1)]},
        ]
        for phase in phases:
            with self.subTest(phase=phase):
                self.assertTrue(is_palindrome(expand(phase, 0)))
                certificate = verify_block_family(3, [phase])
                self.assertEqual(certificate["status"], "not_verified")
                self.assertEqual(certificate["palindromic_parameter"], 0)
        self.assertEqual(verify_block_family(3, [phases[1]])["phase_checks"][0]
                         ["nonpalindrome"]["reason"], "palindrome_for_every_parameter")

    def test_dominance_bound_with_exact_rational_and_sparse_coefficients(self):
        cases = [
            ({0: Fraction(7, 3)}, True, None),
            ({}, False, 0),
            ({0: Fraction(-3, 7), 1: Fraction(1, 7)}, True, None),
            ({0: Fraction(-8, 3), 1: Fraction(1, 3)}, False, 3),
            ({0: Fraction(-16, 5), 2: Fraction(1, 5)}, False, 2),
            ({0: Fraction(19, 7), 2: Fraction(-1, 7)}, True, None),
            ({4: Fraction(1, 11)}, True, None),
        ]
        for polynomial, expected, root in cases:
            with self.subTest(polynomial=polynomial):
                evidence = _nonpalindrome_polynomial(2, polynomial)
                self.assertEqual(evidence["verified"], expected)
                if root is not None:
                    self.assertEqual(evidence["palindromic_parameter"], root)
                if expected and "integer_root_bound" in evidence:
                    bound = evidence["integer_root_bound"]
                    self.assertGreaterEqual(int(evidence["first_q_at_or_above_bound"]), bound)
                    self.assertTrue(all(int(row["q"]) < bound for row in evidence["evaluations"]))
                    self.assertTrue(all(Fraction(row["difference"]) != 0
                                        for row in evidence["evaluations"]))

    def test_corrupted_transition_is_rejected(self):
        phases = blocks_from_rle(rle_proposal(22, 2)["phases"])
        phases[0]["segments"][0]["growth_per_cycle"] += 1
        certificate = verify_block_family(2, phases)
        self.assertEqual(certificate["status"], "not_verified")
        self.assertEqual(certificate["reason"], "reverse_add_polynomial_identity_failed")
        self.assertTrue(certificate["phase_checks"][0]["transition_difference"])

    def test_malformed_and_stationary_inputs_are_rejected(self):
        valid = {"segments": [segment([1, 0], 1, 1)]}
        cases = [(True, [valid]), (1, [valid]), (2.0, [valid]), ("2", [valid]),
                 (2, None), (2, []), (2, (valid,)), (2, [None]), (2, [{}]),
                 (2, [{"segments": []}]), (2, [{"segments": None}]),
                 (2, [{"segments": [None]}]), (2, [{"segments": [{}]}]),
                 (2, [{**valid, "phase": True}]), (2, [{**valid, "phase": 1}])]
        changes = [
            {"word": []}, {"word": (1, 0)}, {"word": [True]}, {"word": [1.0]},
            {"word": [2]}, {"word": [-1]}, {"word": [0, 1]}, {"word": "10"},
            {"initial_repeats": 0}, {"initial_repeats": -1},
            {"initial_repeats": True}, {"initial_repeats": 1.0},
            {"growth_per_cycle": -1}, {"growth_per_cycle": True},
            {"growth_per_cycle": 1.0}, {"growth_per_cycle": 0},
        ]
        for change in changes:
            phase = deepcopy(valid)
            phase["segments"][0].update(change)
            cases.append((2, [phase]))
        for base, phases in cases:
            with self.subTest(base=base, phases=phases):
                certificate = verify_block_family(base, phases)
                self.assertEqual(certificate["status"], "not_verified")
                self.assertTrue(certificate["reason"])
                json.dumps(certificate)


if __name__ == "__main__":
    unittest.main()
