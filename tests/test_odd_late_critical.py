"""Constructive third avoiding paths and mutation-resistant raw replay."""
from copy import deepcopy
import unittest

from lychrelf.odd_late_critical import (
    local_suffix, complete_chain, modular_family, finite_center, literal_finite_control,
)
from scripts.validate_odd_late_critical import (
    verify_local, verify_complete, verify_family, verify_center, verify_literal_finite,
)


def serialized(row):
    import json
    return json.loads(json.dumps(row))


class LateCriticalTests(unittest.TestCase):
    def test_local_small_and_large_exponents(self):
        import json
        for k in (3, 4, 8, 9, 128, 369, 1000):
            verify_local(json.loads(json.dumps(local_suffix(k))))

    def test_complete_paths_both_complement_parities(self):
        import json
        for k in (8, 9, 10, 14):
            row = json.loads(json.dumps(complete_chain(k)))
            self.assertEqual(verify_complete(row), 3*row['pair_count'])

    def test_infinite_family_modular_obstruction(self):
        verify_family(modular_family())

    def test_wrong_raw_input_rejected(self):
        import json
        row = json.loads(json.dumps(local_suffix(9)))
        row['third_word'][5] += 1
        with self.assertRaises(AssertionError): verify_local(row)

    def test_wrong_switch_carry_rejected(self):
        import json
        row = json.loads(json.dumps(local_suffix(8)))
        row['lower_carries'][2][0] ^= 1
        with self.assertRaises(AssertionError): verify_local(row)

    def test_wrong_tail_rejected(self):
        import json
        row = json.loads(json.dumps(local_suffix(9)))
        row['outer_carries'][-1][4] += 1
        with self.assertRaises(AssertionError): verify_local(row)

    def test_wrong_root_rejected(self):
        import json
        row = json.loads(json.dumps(complete_chain(9)))
        row['first_carries'][0][2] = 0
        with self.assertRaises(AssertionError): verify_complete(row)

    def test_bad_exponent_or_nonpositive_base_rejected(self):
        for k in (2, True, 4.0):
            with self.assertRaises(ValueError): local_suffix(k)
        with self.assertRaises(ValueError): complete_chain(3)

    def test_forged_group_obstruction_rejected(self):
        row = deepcopy(modular_family())
        row['negative_one_exponents']['181'] = [4]
        with self.assertRaises(AssertionError): verify_family(row)

    def test_finite_centers_both_parities_and_large_exponents(self):
        for k in (4, 5, 8, 9, 128, 129, 369, 1000):
            self.assertEqual(verify_center(serialized(finite_center(k))), 4)

    def test_literal_finite_entry_and_complete_prefix_join(self):
        for k in (8, 9, 10):
            verify_literal_finite(serialized(literal_finite_control(k)),
                                  serialized(complete_chain(k)), serialized(finite_center(k)))

    def test_wrong_appended_source_pair_rejected(self):
        row = serialized(finite_center(9))
        row['center_layers'][0]['pairs'][0] += 1
        with self.assertRaises(AssertionError): verify_center(row)

    def test_missing_generated_middle_pair_rejected(self):
        row = serialized(finite_center(8))
        row['center_layers'][2]['pairs'].pop()
        with self.assertRaises(AssertionError): verify_center(row)

    def test_incompatible_middle_carry_rejected(self):
        row = serialized(finite_center(9))
        row['center_carries'][1][-1][1] ^= 1
        with self.assertRaises(AssertionError): verify_center(row)

    def test_wrong_terminal_stack_rejected(self):
        row = serialized(finite_center(8))
        row['terminal_stack'][0][0] ^= 1
        with self.assertRaises(AssertionError): verify_center(row)

    def test_wrong_literal_trajectory_rejected(self):
        row = serialized(literal_finite_control(8))
        row['digit_states'][2][20] ^= 1
        with self.assertRaises(AssertionError):
            verify_literal_finite(row, serialized(complete_chain(8)), serialized(finite_center(8)))

    def test_center_exponent_domain(self):
        for k in (3, True, 5.0):
            with self.assertRaises(ValueError): finite_center(k)


if __name__ == '__main__': unittest.main()
