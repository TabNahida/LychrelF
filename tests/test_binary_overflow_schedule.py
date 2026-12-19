"""Tests for exact schedule lifts and independently checkable certificates."""

from copy import deepcopy
from fractions import Fraction
import unittest

from lychrelf.binary_overflow_schedule import primitive_schedules, schedule_lifts
from lychrelf.exterior_block_lift import block_transition, cyclic_edges
from scripts.validate_binary_overflow_schedules import verify_record


class BinaryOverflowScheduleTests(unittest.TestCase):
    def test_lifts_equal_complete_small_width_recurrence(self):
        for word in ((1,), (0, 1), (0, 1, 1, 1)):
            record = schedule_lifts(word, maximum_width=4)
            for layer in record["layers"]:
                width, period = layer["width"], len(word)
                states = {(phase, low, high) for phase in range(period)
                          for low in range(1 << width)
                          for high in range(1 << (width-1), 1 << width)}
                edges = []
                for phase, low, high in states:
                    for carry in (0, 1):
                        _, (next_low, next_high), delta, _ = block_transition(
                            2, width, (low, high), carry)
                        if delta == word[phase]:
                            edges.append(((phase, low, high),
                                          ((phase+1) % period, next_low, next_high), delta, carry))
                recurrent, _ = cyclic_edges(states, edges)
                observed = {layer["states"][index] for index in layer["retained_indices"]}
                self.assertEqual(recurrent, observed)

    def test_schedule_period_is_not_forced_to_be_digit_period(self):
        record = schedule_lifts((0, 1, 1, 1))
        self.assertEqual(record["status"], "empty_recurrent_core")
        self.assertEqual(record["layers"][-1]["width"], 7)
        # Four-step exact-return exclusion ends sooner. This graph deliberately
        # retains all cycles, including longer multiples of the four-step schedule.
        self.assertTrue(record["layers"][5]["retained_indices"])
        control = schedule_lifts((0, 1), maximum_width=8)
        self.assertEqual([len(layer["retained_indices"]) for layer in control["layers"]],
                         [2, 2, 4, 6, 6, 6, 6, 6])

    def test_incomplete_frontiers_and_certificate_tampering(self):
        capped = schedule_lifts((0, 1), maximum_width=8, candidate_cap=7)
        self.assertEqual(capped["status"], "candidate_cap")
        self.assertEqual(capped["unexpanded_frontier"], {"width": 2, "candidate_states": 8})
        record = schedule_lifts((1,))
        verify_record(record, expected_empty=True)
        bad = deepcopy(record)
        bad["layers"][-1]["component_ranks"] = [0]*len(bad["layers"][-1]["component_ranks"])
        with self.assertRaises(AssertionError):
            verify_record(bad, expected_empty=True)
        bad = deepcopy(record)
        bad["layers"][0]["edges"].pop()
        with self.assertRaises(AssertionError):
            verify_record(bad, expected_empty=True)

    def test_primitive_coverage_keeps_all_overflow_as_period_one(self):
        self.assertEqual(primitive_schedules(4), [(1,), (0, 1, 1, 1)])

    def test_real_aggregate_relaxation_does_not_bound_growth(self):
        lows = (Fraction(2, 5), Fraction(4, 5))
        highs = (Fraction(2, 3), Fraction(8, 15))
        carries = (Fraction(4, 45), Fraction(14, 45))
        amplification = Fraction(1)
        for phase in range(2):
            following = 1-phase
            self.assertEqual(lows[following], lows[phase]+highs[phase]-3*carries[phase])
            self.assertEqual(2*highs[following], lows[phase]+highs[phase])
            amplification *= 1+lows[phase]/highs[phase]
        self.assertEqual(amplification, 4)
        self.assertLess(lows[0], Fraction(1, 2))
        self.assertGreater(lows[1], Fraction(1, 2))
        self.assertLess(carries[0], Fraction(1, 4))
        self.assertGreater(carries[1], Fraction(1, 4))


if __name__ == "__main__":
    unittest.main()
