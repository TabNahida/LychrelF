"""Audit arbitrary-gap coverage, longer cycles, and certificate integrity."""

from copy import deepcopy
import unittest

from lychrelf.binary_pulse_language import pair_engine
from scripts.certify_binary_multi_extra_overflow import produce_payload
from scripts.validate_binary_multi_extra_overflow import verify_payload


class BinaryMultiExtraOverflowTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.payload = produce_payload()

    def test_complete_languages_and_alternating_positive_control(self):
        report = verify_payload(self.payload)
        self.assertEqual([row["retained"] for row in report["isolated_pulses"]], [4, 6, 5, 3, 1])
        self.assertEqual([row["retained"] for row in report["double_pulse_clusters"]], [4, 4, 2, 1, 0])
        self.assertEqual([row["retained"] for row in report["alternating_positive_control"]], [2, 3, 3, 3, 3])
        self.assertEqual(report["triple_D"]["D_cubed_edges"], 0)

    def test_longer_temporal_cycles_are_retained(self):
        layer = self.payload["isolated_pulses"]["layers"][3]
        states = layer["states"]
        index = {state: i for i, state in enumerate(states)}
        a, b = index[(46, 59)], index[(54, 58)]
        self.assertIn((a, b, 1), layer["edges"])
        self.assertIn((b, a, 1), layer["edges"])
        self.assertIn(a, layer["retained_indices"])
        self.assertIn(b, layer["retained_indices"])

    def test_gap_closure_includes_more_than_three_A_pairs(self):
        pair = pair_engine(7)
        pulse = (122, 95)
        reached = set(pair(pulse, 1))
        for gap in range(1, 5):
            reached = {target for state in reached for target in pair(state, 0)}
            self.assertEqual(pulse in reached, gap == 4)
        layer = self.payload["isolated_pulses"]["layers"][-1]
        index = layer["states"].index(pulse)
        self.assertIn((index, index, 1), layer["edges"])

    def test_arithmetic_reachability_and_recurrence_tampering_rejected(self):
        bad = deepcopy(self.payload)
        layer = bad["double_pulse_clusters"]["layers"][0]
        next(closure for closure in layer["closures"] if closure["A_positive_closure"])["A_positive_closure"].pop()
        with self.assertRaises(AssertionError):
            verify_payload(bad)
        bad = deepcopy(self.payload)
        bad["isolated_pulses"]["layers"][0]["edges"].pop()
        with self.assertRaises(AssertionError):
            verify_payload(bad)
        bad = deepcopy(self.payload)
        bad["double_pulse_clusters"]["layers"][-1]["retained_indices"] = [0]
        with self.assertRaises(AssertionError):
            verify_payload(bad)
        bad = deepcopy(self.payload)
        bad["mixed_language_counterexample"]["steps"][0]["incoming_high_carry"] ^= 1
        with self.assertRaises(AssertionError):
            verify_payload(bad)


if __name__ == "__main__":
    unittest.main()
