"""All-width reinjection proof, finite controls, and corrupted-proof rejection."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.binary_long_gap_reinjection import guard_bound, unsafe_four_guards
from lychrelf.binary_output_language import accepts
from scripts.validate_binary_backward_padding import verify_inverse_stage
from scripts.validate_binary_long_gap_reinjection import (
    validate, verify_contract, verify_controls, verify_p1_invariants,
    verify_ten_guard_prefix,
)

ROOT = Path(__file__).resolve().parents[1]


class LongGapReinjectionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = json.loads(gzip.decompress(
            (ROOT / "results/binary_long_gap_reinjection_certificate.json.gz").read_bytes()))

    def test_complete_independent_certificate(self):
        result = validate(self.certificate)
        self.assertEqual(result["status"], "passed")
        self.assertEqual(result["preserved_non_overview_bindings"], 968)
        self.assertEqual(result["next_prefix_guaranteed_from_wait_count"], 16)
        self.assertEqual(result["zero_stripped_output_width_increment_bound"], 13)
        self.assertFalse(result["arbitrary_completed_return_exclusion_asserted"])

    def test_unsafe_language_includes_all_short_zero_words(self):
        dfa = unsafe_four_guards()
        for width in range(11):
            for value in range(1 << width):
                guarded = width >= 8 and value % 16 == 0 and value < 1 << (width - 4)
                self.assertEqual(accepts(dfa, value, width), not guarded)

    def test_backward_terminal_acceptance_mutation_is_rejected(self):
        stage = copy.deepcopy(self.certificate["backward_stages"][0])
        stage["automaton"]["accepting"] = []
        with self.assertRaises(AssertionError):
            verify_inverse_stage(self.certificate["unsafe_four_guard_language"], stage)

    def test_false_final_inverse_acceptance_is_rejected(self):
        stage = copy.deepcopy(self.certificate["backward_stages"][-1])
        stage["automaton"]["accepting"] = [0]
        with self.assertRaises(AssertionError):
            verify_inverse_stage(self.certificate["backward_stages"][-2]["automaton"], stage)

    def test_E_stripping_self_loop_mutation_is_rejected(self):
        certificate = copy.deepcopy(self.certificate)
        dfa = certificate["P1_image_stage"]["automaton"]
        dfa["rows"][dfa["start"]][2] = -1
        with self.assertRaises(AssertionError):
            verify_p1_invariants(certificate)

    def test_missing_central_carry_transition_is_rejected(self):
        proof = copy.deepcopy(self.certificate["ten_guard_prefix"])
        proof["stages"][-1]["transitions"].pop()
        with self.assertRaises(AssertionError):
            verify_ten_guard_prefix(proof)

    def test_wrong_boundary_destination_is_rejected(self):
        proof = copy.deepcopy(self.certificate["ten_guard_prefix"])
        proof["stages"][-1]["transitions"][0][2] += 1
        with self.assertRaises(AssertionError):
            verify_ten_guard_prefix(proof)

    def test_wrong_carry_word_is_rejected(self):
        proof = copy.deepcopy(self.certificate["ten_guard_prefix"])
        proof["carry_word"][7] = 0
        with self.assertRaises(AssertionError):
            verify_ten_guard_prefix(proof)

    def test_unrestricted_three_wait_guard_overclaim_is_rejected(self):
        certificate = copy.deepcopy(self.certificate)
        certificate["waiting_recovery_controls"][0]["output_zero_guards"] = 4
        with self.assertRaises(AssertionError):
            verify_controls(certificate)

    def test_strengthened_thresholds_and_infinite_orbit_claim_are_rejected(self):
        mutations = {"next_prefix_guaranteed_from_wait_count": 15,
                     "zero_stripped_output_width_increment_bound": 12,
                     "guard_bound_for_g_at_least_3": "floor(g/2)+3",
                     "infinite_completed_return_orbit_asserted": True}
        for field, value in mutations.items():
            with self.subTest(field=field):
                certificate = copy.deepcopy(self.certificate)
                certificate[field] = value
                with self.assertRaises(AssertionError):
                    verify_contract(certificate)

    def test_guard_formula_domain_and_boundary_cases(self):
        self.assertEqual([guard_bound(g) for g in (3, 4, 5, 6, 16)], [4, 4, 4, 5, 10])
        for gap in (-1, 0, 1, 2, 3.0, True, "3"):
            with self.subTest(gap=gap), self.assertRaises(ValueError):
                guard_bound(gap)


if __name__ == "__main__":
    unittest.main()
