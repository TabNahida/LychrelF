"""Controls for cycle-band counting and the exact period-six inclusion."""

import copy
import unittest

from lychrelf.binary_waiting_periods import candidate_count, inclusion_product, period_bound


class BinaryWaitingPeriodTests(unittest.TestCase):
    def test_candidate_count_from_actual_digits(self):
        for width in range(2, 13):
            words = [x for x in range(1 << width)
                     if x >= 1 << (width-1) and x % 2 and x % 3 == (1 << width) % 3]
            self.assertEqual(len(words), candidate_count(width))
        self.assertEqual(period_bound(3), 2)
        self.assertEqual(period_bound(13), 2730)
        with self.assertRaises(ValueError):
            period_bound(2)

    def test_inclusion_rejects_unmatched_finite_centers(self):
        short = {"initial_states": [[1]], "states": [
            {"state": [1], "odd_center_accepting": True, "edges": []}]}
        long = {"initial_states": [0], "states": [
            {"id": 0, "state": [[], [], [1]], "odd_center": True, "edges": []}]}
        self.assertEqual(inclusion_product(long, short)["product_states"], 1)
        missing = copy.deepcopy(short)
        missing["states"][0]["odd_center_accepting"] = False
        with self.assertRaises(AssertionError):
            inclusion_product(long, missing)
        short["states"][0]["edges"] = [{"target": [1], "low_w_digit": 0,
                                          "high_w_digit": 0, "even_center_accepting": False}]
        long["states"][0]["edges"] = [{"target": 0, "low": 0, "high": 0, "even_center": True}]
        with self.assertRaises(AssertionError):
            inclusion_product(long, short)


if __name__ == "__main__":
    unittest.main()
