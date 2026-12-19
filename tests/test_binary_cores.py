"""Cross-check finite-core proofs against independent digit arithmetic."""

import json
from pathlib import Path
import unittest

from lychrelf.binary_cores import (
    adjacent_core,
    balanced_core,
    binary_core_family,
    binary_core_map,
    binary_core_phases,
    binary_core_seed,
    block_core,
    certify_binary_core,
    classify_binary_cores,
    reverse_bits,
    verify_binary_core,
)
from lychrelf.core import digits_from_int, int_from_digits, is_palindrome, reverse_add


class BinaryCoreTests(unittest.TestCase):
    def test_two_step_identity_for_every_short_odd_core_even_when_it_does_not_close(self):
        for width in range(1, 10):
            bound = 1 << width
            for value in range(1, bound, 2):
                core = format(value, f"0{width}b")
                for k in (2, 3, 6):
                    seed = int("10" + "1" * k + core + "0" * (k + 1), 2)
                    digits = digits_from_int(seed, 2)
                    for _ in range(2):
                        digits = reverse_add(digits, 2).result
                    q = 1 << k
                    expected = 12 * bound * q * q + 2 * (
                        binary_core_map(value, width) - 2 * bound) * q
                    self.assertEqual(int_from_digits(digits, 2), expected)

    def test_leading_zero_widths_and_failure_boundaries(self):
        self.assertEqual(reverse_bits(1, 4), 8)
        self.assertEqual(reverse_bits(1, 5), 16)
        self.assertEqual(binary_core_map(1, 2), 5)
        self.assertEqual(binary_core_map(1, 4), 11)
        for core, failure in (
            ("11", "first_image_exceeds_core_width"),
            ("011", "first_image_is_even"),
            ("001", "four_step_return_identity_fails"),
        ):
            certificate = verify_binary_core(core)
            self.assertEqual(certificate["status"], "binary_core_criterion_not_satisfied")
            self.assertEqual(certificate["failure"], failure)
            with self.assertRaises(ValueError):
                binary_core_phases(core)

    def test_free_parameter_core_identities(self):
        for m in range(21):
            core = block_core(m)
            certificate = verify_binary_core(core)
            p = 8 ** m
            self.assertEqual(certificate["status"], "verified_binary_core")
            self.assertEqual(certificate["first_image_core"], "01" + "110" * m + "011")
            self.assertEqual(certificate["first_step"]["value"], (16 * p - 9) // 7)
            self.assertEqual(certificate["first_step"]["central_reversal"], (304 * p - 24) // 7)
            self.assertEqual(certificate["second_step"]["central_reversal"], (464 * p - 9) // 7)
        for s in range(2, 22):
            p = 1 << s
            for constructor, first, v, vp in (
                (balanced_core, "1" + balanced_core(s),
                 160 * p*p + 24*p - 6, 272 * p*p + 60*p - 15),
                (adjacent_core, "101" + "0" * (s - 1) + "10" + "1" * s + "01",
                 80 * p*p + 30*p - 6, 136 * p*p + 24*p - 15),
            ):
                certificate = verify_binary_core(constructor(s))
                self.assertEqual(certificate["status"], "verified_binary_core")
                self.assertEqual(certificate["first_image_core"], first)
                self.assertEqual(certificate["first_step"]["central_reversal"], v)
                self.assertEqual(certificate["second_step"]["central_reversal"], vp)

    def test_all_four_transitions_and_nonpalindromes_with_independent_digit_engine(self):
        cores = ["01", "01010100101"]
        cores += [block_core(m) for m in (0, 1, 2, 5, 12)]
        cores += [constructor(s) for constructor in (balanced_core, adjacent_core)
                  for s in (2, 3, 9, 16)]
        for core in cores:
            for k in (2, 3, 7):
                phases = binary_core_family(core, k)
                successors = phases[1:] + (binary_core_family(core, k + 1)[0],)
                self.assertEqual(int_from_digits(phases[0], 2), binary_core_seed(core, k))
                for phase, successor in zip(phases, successors):
                    with self.subTest(core=core, k=k):
                        self.assertFalse(is_palindrome(phase))
                        self.assertEqual(reverse_add(phase, 2).result, successor)

    def test_generated_templates_receive_independent_polynomial_certificates(self):
        for core in ("01", block_core(0), block_core(3), balanced_core(2),
                     balanced_core(9), adjacent_core(2), adjacent_core(4), "01010100101"):
            for minimum in (2, 4):
                certificate = certify_binary_core(core, minimum)
                self.assertEqual(certificate["status"], "verified_symbolic_family")
                self.assertFalse(certificate["seed_prefix_verified"])
                self.assertEqual(json.loads(json.dumps(certificate)), certificate)
                phases = binary_core_phases(core, minimum)
                for m in (0, 1, 5):
                    expected = binary_core_family(core, minimum + m)
                    for phase, word in zip(phases, expected):
                        most_first = tuple(digit for digit, initial, growth in zip(
                            phase["digits_most_first"], phase["initial_lengths"],
                            phase["growth_per_cycle"]) for _ in range(initial + m * growth))
                        self.assertEqual(most_first[::-1], word)

    def test_catalogue_representatives_match_the_documented_phase(self):
        path = Path(__file__).resolve().parents[1] / "results/family_catalogue_1_1024.json"
        catalogue = json.loads(path.read_text())
        correspondences = {
            22: ("01", 2, 0),
            77: (block_core(0), 2, 0),
            442: (balanced_core(9), 4, 0),
            537: (adjacent_core(4), 2, 0),
            775: (block_core(1), 3, 1),
        }
        for group in catalogue["groups"]:
            if group["base"] != 2:
                continue
            core, k, index = correspondences[group["representative_seed_decimal"]]
            phase = group["representative_phases"][index]
            for m in (0, 1, 4):
                word = "".join(str(digit) * (initial + m * growth)
                               for digit, initial, growth in zip(
                                   phase["digits_most_first"], phase["initial_lengths"],
                                   phase["growth_per_cycle"]))
                self.assertEqual(int(word, 2), binary_core_seed(core, k + m))

    def test_exhaustive_short_core_counts_and_rejections(self):
        report = classify_binary_cores(14)
        counts = [1, 0, 1, 0, 0, 1, 0, 1, 2, 2, 2, 4, 4]
        self.assertEqual(report["counts_by_width"], {
            str(width): count for width, count in enumerate(counts, 2)})
        self.assertEqual(report["tested_core_count"], (1 << 13) - 1)
        self.assertEqual(report["accepted_core_count"], sum(counts))
        self.assertFalse(report["orbit_equivalence_deduplicated"])
        for row in report["accepted"]:
            certificate = certify_binary_core(row["core"])
            self.assertEqual(certificate["status"], "verified_symbolic_family")

    def test_invalid_parameters(self):
        for function, args, error in (
            (reverse_bits, (1, 0), ValueError),
            (reverse_bits, (8, 3), ValueError),
            (reverse_bits, (True, 3), TypeError),
            (binary_core_map, (2, 3), ValueError),
            (binary_core_map, (-1, 3), ValueError),
            (verify_binary_core, ("",), ValueError),
            (verify_binary_core, ("0121",), ValueError),
            (verify_binary_core, ("010",), ValueError),
            (verify_binary_core, (1,), TypeError),
            (block_core, (-1,), ValueError),
            (block_core, (True,), TypeError),
            (balanced_core, (1,), ValueError),
            (adjacent_core, (1,), ValueError),
            (binary_core_family, ("01", 1), ValueError),
            (classify_binary_cores, (1,), ValueError),
        ):
            with self.subTest(function=function.__name__, args=args):
                with self.assertRaises(error):
                    function(*args)


if __name__ == "__main__":
    unittest.main()
