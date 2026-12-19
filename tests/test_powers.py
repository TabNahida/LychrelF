"""Cross-check the general power-of-two construction and its exact certificates."""

import json
import unittest

from lychrelf.binary import family as binary_family
from lychrelf.core import int_from_digits, is_palindrome, reverse_add
from lychrelf.powers import (
    power_of_two_family,
    power_of_two_phases,
    power_of_two_seed,
    verify_power_of_two_family,
)


def reverse_integer(digits, base):
    value = 0
    for digit in digits:
        value = value * base + digit
    return value


def expected_values(base, k, label):
    q = base**k
    common = base + 1
    x = common * (base**3 * q*q - base * common * q + 1)
    e = common * (base**3 * q - base)
    j = base * (base**2 - 1) * q
    y = common * (base**4 * q*q - base * (base**2 + 1) * q + 1)
    f = common * (base**4 * q - base)
    if label == "A":
        return common * (base**3 * q*q - base*q), (base**2 - 1) * (base**2*q - 1)
    if label == "H":
        return base//2 * x + e, base//2 * x + j
    if label == "D":
        return common * (base**4 * q*q - base*q), (base**2 - 1) * (base**3*q - 1)
    kind, parameter = label.split("_")
    t = int(parameter)
    return (t*x + e, t*x) if kind == "P" else (t*y + f, t*y)


class PowerOfTwoFamilyTests(unittest.TestCase):
    def test_word_values_reversals_and_transitions(self):
        for exponent in range(1, 10):
            base = 1 << exponent
            for k in (2, 3, 5):
                phases = power_of_two_phases(base, k)
                words = power_of_two_family(base, k)
                self.assertEqual(len(words), 2 * exponent + 2)
                self.assertEqual(int_from_digits(words[0], base), power_of_two_seed(base, k))
                successors = words[1:] + (power_of_two_family(base, k + 1)[0],)
                for phase, word, successor in zip(phases, words, successors):
                    with self.subTest(base=base, k=k, phase=phase["label"]):
                        value, reversal = expected_values(base, k, phase["label"])
                        self.assertEqual(int_from_digits(word, base), value)
                        self.assertEqual(reverse_integer(word, base), reversal)
                        self.assertFalse(is_palindrome(word))
                        self.assertEqual(reverse_add(word, base).result, successor)

    def test_symbolic_certificates_in_multiple_bases_and_parameter_origins(self):
        for exponent in range(1, 9):
            base = 1 << exponent
            for min_k in (2, 4):
                with self.subTest(base=base, min_k=min_k):
                    certificate = verify_power_of_two_family(base, min_k)
                    self.assertEqual(certificate["status"], "verified_symbolic_family")
                    self.assertEqual(certificate["period"], 2 * exponent + 2)
                    self.assertFalse(certificate["seed_prefix_verified"])
                    self.assertFalse(certificate["construction"]["novelty_claimed"])
                    self.assertEqual(json.loads(json.dumps(certificate)), certificate)

    def test_affine_templates_match_later_parameter_values(self):
        for base in (2, 4, 8, 32):
            phases = power_of_two_phases(base)
            for m in (0, 1, 4):
                words = power_of_two_family(base, 2 + m)
                for phase, word in zip(phases, words):
                    most_first = tuple(digit for digit, initial, growth in zip(
                        phase["digits_most_first"], phase["initial_lengths"],
                        phase["growth_per_cycle"])
                        for _ in range(initial + m * growth))
                    self.assertEqual(most_first[::-1], word)

    def test_binary_specialization_is_the_known_rotated_family(self):
        for k in (2, 3, 5):
            old = binary_family(k)
            next_old = binary_family(k + 1)
            self.assertEqual(power_of_two_family(2, k),
                             (old[2], old[3], next_old[0], next_old[1]))
        self.assertEqual(power_of_two_seed(2), 360)
        self.assertEqual([int_from_digits(word, 2) for word in power_of_two_family(2)],
                         [360, 405, 744, 837])

    def test_invalid_parameters(self):
        functions = (power_of_two_phases, power_of_two_seed,
                     power_of_two_family, verify_power_of_two_family)
        for function in functions:
            for base, error in ((True, TypeError), (2.0, TypeError), ("2", TypeError),
                                (-2, ValueError), (0, ValueError), (1, ValueError),
                                (3, ValueError), (6, ValueError), (10, ValueError)):
                with self.subTest(function=function.__name__, base=base):
                    with self.assertRaises(error):
                        function(base)
            for k, error in ((True, TypeError), (2.0, TypeError), ("2", TypeError),
                             (-1, ValueError), (0, ValueError), (1, ValueError)):
                with self.subTest(function=function.__name__, k=k):
                    with self.assertRaises(error):
                        function(2, k)


if __name__ == "__main__":
    unittest.main()
