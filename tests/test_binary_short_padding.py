"""Finite-center boundary checks and rejection of incomplete certificates."""
import copy
import unittest

from lychrelf.binary_short_padding import TemporalGraph, direct, operations
from scripts.validate_binary_short_padding import Checker, full_integer


class ShortPaddingTests(unittest.TestCase):
    def test_recognizer_against_full_integer_arithmetic(self):
        for gap in range(4):
            graph = TemporalGraph(gap)
            for width in range(7):
                for value in range(1 << width):
                    output = full_integer(value, width, gap)
                    self.assertEqual(direct(value, width, gap), output)
                    self.assertEqual(graph.recognizes(value, width), output is not None)

    def test_small_inputs_include_a_real_completion(self):
        self.assertEqual(direct(17, 5, 1), (0, 10))
        self.assertEqual(direct(17, 5, 1), full_integer(17, 5, 1))
        with self.assertRaises(ValueError):
            operations(4)

    def test_independent_certificate_and_missing_transition(self):
        certificate = TemporalGraph(0).certificate()
        Checker(0).verify(certificate)
        broken = copy.deepcopy(certificate)
        i = next(i for i, row in enumerate(broken["successors"]) if row)
        broken["successors"][i].pop()
        with self.assertRaises(AssertionError):
            Checker(0).verify(broken)

    def test_false_completeness_is_rejected(self):
        with self.assertRaises(AssertionError):
            Checker(0).verify({"complete": False})


if __name__ == "__main__":
    unittest.main()
