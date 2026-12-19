"""Controls for the half-rate invariant and its terminating waiting decision."""

import unittest

from lychrelf.binary_variable_returns import actual_gap_pair
from lychrelf.binary_waiting_half_rate import build_certificate, classify_waiting_with_proved_bound
from lychrelf.binary_waiting_loops import normalize_middle, pad_middle


class WaitingHalfRateTests(unittest.TestCase):
    def test_complete_language_invariant(self):
        certificate = build_certificate()
        self.assertEqual(len(certificate["forward_image_stages"][-1]["automaton"]["rows"]), 425)
        self.assertEqual(len(certificate["normalized_complement"]["rows"]), 427)
        self.assertEqual(len(certificate["normalized_pattern_preimage"]["rows"]), 707)
        for key, count in (("base_empty_intersection", 3), ("invariant_empty_intersection", 5)):
            self.assertEqual(len(certificate[key]["states"]), count)
            self.assertTrue(certificate[key]["empty"])

    def test_half_rate_and_width_in_existing_small_range(self):
        for n in range(11):
            for x in range(1 << n):
                _, initial_width, initial_padding = normalize_middle(x, n)
                value, width = x, n
                for g in range(1, 13):
                    result = actual_gap_pair(value, width)
                    if result["kind"] != "loop":
                        break
                    value, width = result["middle"], result["middle_width"]
                    _, normalized_width, padding = normalize_middle(value, width)
                    self.assertGreaterEqual(padding, initial_padding+(g-1)//2)
                    self.assertLessEqual(normalized_width, initial_width+2-(g % 2))

    def test_exact_cycle_exit_and_padding_fates(self):
        for value, width, expected in ((33, 6, "reset"), (0, 0, "first_carry_failure"),
                                       (5, 3, "infinite_wait"), (143, 8, "infinite_wait"),
                                       (12448819, 24, "infinite_wait")):
            original = classify_waiting_with_proved_bound(value, width)
            self.assertEqual(original["kind"], expected)
            for pairs in (1, 3, 12):
                padded = classify_waiting_with_proved_bound(*pad_middle(value, width, pairs))
                self.assertEqual(padded["path"], original["path"])
                self.assertEqual(padded["kind"], expected)
                self.assertEqual(padded["initial_padding"], original["initial_padding"]+pairs)
        result = classify_waiting_with_proved_bound(143, 8)
        self.assertEqual(result["absorptions"][:3], [1, 0, 0])
        self.assertEqual(result["path"][1:4], [[65, 7], [163, 8], [383, 9]])


if __name__ == "__main__":
    unittest.main()
