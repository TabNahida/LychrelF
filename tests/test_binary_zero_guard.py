"""All-width graph closure, exact finite centers, and necessary hypotheses."""
import copy
import json
from pathlib import Path
import unittest

from lychrelf.binary_zero_guard import (
    direct_reduced, guarded_prefix_control, recognizes,
)
from scripts.validate_binary_zero_guard import (
    full_prefix, reference_reduced, validate, verify_graph,
)

ROOT = Path(__file__).resolve().parents[1]


class BinaryZeroGuardTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = json.loads((ROOT / "results/binary_zero_guard_certificate.json").read_text())

    def test_complete_graph_and_full_integer_controls_are_independently_validated(self):
        result = validate(self.certificate)
        self.assertEqual(result["graph"]["complete_states"], 285)
        self.assertEqual(result["graph"]["complete_edges"], 359)
        self.assertEqual(result["identities"]["full_integer_identity_controls"], 2047)

    def test_deleted_successor_cannot_be_claimed_complete(self):
        graph = copy.deepcopy(self.certificate["graph"])
        next(row for row in graph["successors"] if row).pop()
        with self.assertRaises(AssertionError):
            verify_graph(graph)

    def test_changed_center_acceptance_is_rejected(self):
        graph = copy.deepcopy(self.certificate["graph"])
        graph["center_acceptance_masks"][0] = 1
        with self.assertRaises(AssertionError):
            verify_graph(graph)

    def test_unrestricted_finite_recognizer_matches_bit_column_arithmetic(self):
        for width in range(1, 9):
            for middle in range(1 << width):
                independent = reference_reduced(middle, width)
                self.assertEqual(direct_reduced(middle, width), independent)
                self.assertEqual(recognizes(middle, width), independent["status"] == "accepted")

    def test_endpoint_hypothesis_has_an_accepting_negative_control(self):
        self.assertTrue(recognizes(2, 6))
        self.assertEqual(direct_reduced(2, 6)["status"], "accepted")
        self.assertFalse(recognizes(1, 1))
        self.assertEqual(direct_reduced(1, 1)["status"], "domain_exit")

    def test_two_symmetric_zero_guards_are_insufficient(self):
        _, carries, failure = full_prefix(44, 11)
        self.assertIsNone(failure)
        self.assertEqual(carries[17], 0)
        digits = format(44, "011b")
        self.assertTrue(digits.startswith("00") and digits.endswith("00"))
        self.assertFalse(digits.endswith("000"))

    def test_empty_and_long_guarded_words_obey_the_reduction(self):
        for middle, width in ((0, 0), (0, 64), (1, 64), ((1 << 64) - 1, 64),
                              (0x9669966996699669, 64)):
            control = guarded_prefix_control(middle, width)
            phases, carries, failure = full_prefix(middle * 8, width + 6)
            self.assertEqual(control["phase_seven"], phases[7])
            self.assertEqual(control["phase_thirteen"], phases[13])
            self.assertEqual(control["prefix_carries"], carries)
            self.assertEqual(control["prefix_failure"], failure)


if __name__ == "__main__":
    unittest.main()
