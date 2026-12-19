import copy
import importlib.util
import json
from pathlib import Path
import unittest

from lychrelf.binary_waiting_loops import (
    build_certificate, classify_initial_middles, normalize_middle,
    pad_middle, reset_recovery, waiting_family,
)

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location(
    "waiting_loops_validator", ROOT / "scripts/validate_binary_waiting_loops.py")
VALIDATOR = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(VALIDATOR)


class BinaryWaitingLoopTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = json.loads(json.dumps(build_certificate()))

    def test_complete_independent_actual_integer_audit(self):
        report = VALIDATOR.check_certificate(self.certificate, check_hashes=False)
        self.assertEqual(report["classified_initial_middles"], 8191)
        self.assertEqual(report["classification_totals"]["cycle"], 1066)
        self.assertEqual(report["normalized_cycles"], 9)

    def test_normalization_preserves_leading_zeroes_and_padding(self):
        for middle, width in ((0, 0), (0, 3), (3, 3), (5, 3), (13, 4)):
            normalized = normalize_middle(middle, width)
            for count in range(4):
                padded, padded_width = pad_middle(middle, width, count)
                value, length, removed = normalize_middle(padded, padded_width)
                self.assertEqual((value, length), normalized[:2])
                self.assertEqual(removed, normalized[2] + count)
        self.assertEqual(waiting_family(0), (5, 3))
        self.assertEqual(waiting_family(0, 1), (13, 4))

    def test_recovery_distinguishes_visible_return_from_prescribed_carry(self):
        unpadded = reset_recovery(63, 6)
        self.assertEqual(unpadded["recovery_high_carries"], [0, 1])
        self.assertEqual((unpadded["final_middle"], unpadded["final_width"]), (135, 8))
        padded = reset_recovery(63, 6, 1)
        self.assertEqual(padded["recovery_high_carries"], [0, 0])
        self.assertEqual((padded["final_middle"], padded["final_width"]), (270, 10))
        self.assertTrue(reset_recovery(3, 2, 2)["recovery_palindrome"])
        self.assertFalse(reset_recovery(15, 4, 2)["recovery_palindrome"])

    def test_small_caps_remain_unresolved(self):
        for result in (classify_initial_middles(5, maximum_maps=1),
                       classify_initial_middles(5, maximum_visited_width=2)):
            self.assertGreater(result["totals"]["cap_incomplete"], 0)

    def test_false_exit_and_lost_width_are_rejected(self):
        damaged = copy.deepcopy(self.certificate["classification"])
        damaged["outcomes"][-1]["status"] = "cycle"
        with self.assertRaises(AssertionError):
            VALIDATOR.check_classification(damaged)
        damaged = copy.deepcopy(self.certificate)
        damaged["family_samples"][0]["next_width"] -= 1
        with self.assertRaises(AssertionError):
            VALIDATOR.check_family(damaged)


if __name__ == "__main__":
    unittest.main()
