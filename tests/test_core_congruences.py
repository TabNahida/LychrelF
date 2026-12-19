import math
import unittest

from lychrelf.core_congruences import (
    candidate_values, minimum_modular_radius, return_progression,
    universal_radius_divisor,
)
from scripts.long_core_return_automaton import analyze
from scripts.validate_long_core_returns import scalar_return


class CoreCongruenceTests(unittest.TestCase):
    def test_progression_equals_both_congruences_over_complete_residue_system(self):
        for base in range(2, 35):
            for radius in range(1, 10):
                coefficient = (16**radius - 1) // 3
                for width in (0, 1):
                    progression = return_progression(base, radius, width)
                    for value in range(math.lcm(base-1, base+1)):
                        expected = (coefficient*(3*value-1) % (base-1) == 0
                                    and (value-(-1)**width) % (base+1) == 0)
                        actual = (progression is not None
                                  and (value-progression[0]) % progression[1] == 0)
                        self.assertEqual(actual, expected, (base, radius, width, value))

    def test_no_small_exact_return_is_discarded(self):
        for base in range(2, 8):
            for radius in range(1, 6):
                for width in range(5):
                    candidates = set(candidate_values(base, radius, width))
                    for value in range(base**width):
                        digits = [(value // base**i) % base for i in reversed(range(width))]
                        if scalar_return(base, radius, digits):
                            self.assertIn(value, candidates, (base, radius, digits))

    def test_exact_radius_divisor_matches_repeated_affine_map(self):
        for base in range(2, 45):
            for value in range(base-1):
                period = minimum_modular_radius(base, value)
                current = value
                for radius in range(1, 2*(base-1)+1):
                    current = (16*current-5) % (base-1)
                    self.assertEqual(current == value,
                                     period is not None and radius % period == 0)

    def test_three_adic_bound_and_odd_base_exception(self):
        self.assertEqual(universal_radius_divisor(28), 27)
        self.assertIsNone(return_progression(28, 9, 5))
        self.assertIsNotNone(return_progression(28, 27, 5))
        self.assertIsNone(minimum_modular_radius(3, 0))
        self.assertEqual(minimum_modular_radius(3, 1), 1)
        self.assertEqual(minimum_modular_radius(14, 0), 3)
        self.assertEqual(minimum_modular_radius(14, 9), 1)

    def test_filtered_short_search_retains_positive_control_and_counts(self):
        result = analyze(2, 2, max_states=1)
        self.assertEqual(result['short_cores_total'], 7)
        self.assertEqual(result['short_cores_checked'], 1)
        self.assertEqual(result['short_cores_excluded_by_congruence'], 6)
        self.assertIn([0, 1], [w['digits_most_first'] for w in result['witnesses']])


if __name__ == '__main__':
    unittest.main()
