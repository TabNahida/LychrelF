import unittest

from lychrelf.core_endpoints import recurrent_endpoint_candidate
from lychrelf.normalized_core_search import (
    candidate_count, explore_normalized_core, normalized_candidates, normalized_step,
)
from scripts.validate_normalized_core_termination import digit_oracle, to_digits


class NormalizedCoreSearchTests(unittest.TestCase):
    def test_complete_candidate_sets_against_every_small_fixed_width_value(self):
        for base in range(2, 14):
            for width in range(5):
                actual = list(normalized_candidates(base, width))
                expected = {value for value in range(base**width)
                            if value % base != 0
                            and (value-(-1)**width) % (base+1) == 0
                            and recurrent_endpoint_candidate(value, base, width)}
                self.assertEqual(len(actual), len(set(actual)))
                self.assertEqual(set(actual), expected)
                self.assertEqual(candidate_count(base, width), len(expected))

    def test_scalar_map_matches_complement_digit_oracle_on_valid_and_invalid_inputs(self):
        for base in range(2, 11):
            for width in range(5):
                for value in range(base**width):
                    scalar = normalized_step(value, base, width)
                    digits = digit_oracle(to_digits(value, base, width), base)
                    if isinstance(digits, str):
                        self.assertEqual(scalar, digits)
                    else:
                        word, padding = digits
                        self.assertEqual(scalar, (sum(d*base**i for i, d in enumerate(word)),
                                                  len(word), padding))

    def test_cycle_certificate_and_long_terminating_orbit(self):
        binary = explore_normalized_core(1, 2, 2)
        self.assertEqual(binary['status'], 'normalized_cycle_found')
        self.assertEqual(binary['period_core_steps'], 2)
        self.assertEqual(binary['shell_gain'], 1)
        # This starting core grows well beyond its input width before failure.
        result = explore_normalized_core(256439, 14, 7)
        self.assertEqual(result['status'], 'image_outside_width')
        self.assertEqual(result['steps_completed'], 364)
        self.assertEqual(result['maximum_visited_width'], 371)

    def test_caps_remain_unresolved_and_do_not_hide_an_exact_repetition(self):
        self.assertEqual(explore_normalized_core(1, 14, 2, max_steps=1)['status'],
                         'unresolved_step_limit')
        self.assertEqual(explore_normalized_core(1, 14, 2, max_width=2)['status'],
                         'unresolved_width_limit')
        self.assertEqual(explore_normalized_core(1, 2, 2, max_steps=2)['status'],
                         'normalized_cycle_found')


if __name__ == '__main__':
    unittest.main()
