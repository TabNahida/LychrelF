"""Exact short-core reduction, universal reset, and explicit trace outcomes."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"scripts"))
from short_absorption_core_dynamics import digit_core_step, reduced_seed, trace_digit_core


class ShortAbsorptionCoreTests(unittest.TestCase):
    def test_exact_absorption_reduction(self):
        for base in range(4, 42, 2):
            q = base//2
            for variant in (0, 1):
                for parameter in range(q-variant, base-variant):
                    digit = 2*parameter-base+1+2*variant
                    self.assertEqual(digit_core_step([q, parameter, parameter+variant, q-1+variant], base),
                                     (reduced_seed(base, digit), 1))

    def test_uniform_reset_to_Q7(self):
        for digit in range(3, 70):
            base = 4*digit-2
            middle, padding = digit_core_step(reduced_seed(base, digit), base)
            self.assertEqual(padding, 0)
            self.assertEqual(digit_core_step(middle, base), (reduced_seed(base, 7), 1))

    def test_positive_cycle_failure_and_resource_cap(self):
        cycle = trace_digit_core(26, reduced_seed(26, 7))
        self.assertEqual(cycle["status"], "normalized_cycle_found")
        self.assertEqual(cycle["primitive_core_period"], 2)
        failure = trace_digit_core(26, [1, 2, 0])
        self.assertEqual(failure["status"], "image_outside_width")
        capped = trace_digit_core(326, [1, 2, 0], max_steps=10)
        self.assertEqual(capped["status"], "unresolved_step_limit")
        self.assertEqual(capped["steps_completed"], 10)


if __name__ == "__main__":
    unittest.main()
