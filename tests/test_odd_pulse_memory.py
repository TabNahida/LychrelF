"""Meaningful arithmetic, scope, and certificate mutation checks."""
from copy import deepcopy
from itertools import product
import json
import unittest

from lychrelf.odd_pulse_memory import (
    endpoint_exchange, normalized, normalized_inverse, pulse_tail_control, seed_case,
)
from scripts.validate_odd_pulse_memory import verify_control, verify_scope, verify_seed
from scripts.validate_odd_single_critical_depth import integer_columns


def canonical(value):
    return json.loads(json.dumps(value))


class OddPulseMemoryTests(unittest.TestCase):
    def test_all_unbounded_seed_residues(self):
        for residue in range(3, 64, 4):
            self.assertEqual(verify_seed(canonical(seed_case(residue)), residue), 44)

    def test_seed_mutation_rejected(self):
        record = canonical(seed_case(27))
        record['layers'][-1][0]['stack'][1][4][1] += 1
        with self.assertRaises(AssertionError):
            verify_seed(record, 27)

    def test_unbounded_domain_mutation_rejected(self):
        record = canonical(seed_case(3))
        record['parameter_domain'][1] = 1000000
        with self.assertRaises(AssertionError):
            verify_seed(record, 3)

    def test_critical_a_raw_control(self):
        result = verify_control(canonical(pulse_tail_control(887)))
        self.assertEqual(result['delay_from_first_critical'], 29)

    def test_critical_d_raw_control(self):
        record = canonical(pulse_tail_control(3327))
        result = verify_control(record)
        self.assertEqual(result['delay_from_first_critical'], 13)
        self.assertTrue(record['complement_first_site'])

    def test_tail_state_mutation_rejected(self):
        record = canonical(pulse_tail_control(887))
        record['layers'][1]['states'][0][-1] += 1
        with self.assertRaises(AssertionError):
            verify_control(record)

    def test_scope_does_not_assert_uniform_extinction(self):
        data = {'schema': 'odd-pulse-memory-v1',
                'base_scope': 'stationary-positive odd b>=51, q=2, v2(b+5)=2',
                'uniform_three_history_reduction': True, 'uniform_four_column_seed': True,
                'uniform_half_period_congruent_two_mod_four': True,
                'exact_tail_from_reset_superset': True, 'uniform_tail_extinction_asserted': False,
                'uniform_three_row_normalized_reset_asserted': False,
                'ordinary_lychrel_existence_asserted': False}
        verify_scope(data)
        for name in ('uniform_tail_extinction_asserted', 'uniform_three_row_normalized_reset_asserted',
                     'ordinary_lychrel_existence_asserted'):
            mutated = deepcopy(data)
            mutated[name] = True
            with self.assertRaises(AssertionError):
                verify_scope(mutated)

    def test_normalized_relation_matches_all_raw_edges(self):
        for base in (2, 3, 5, 7):
            rows = {normalized(row) for row in product((0, 1), (0, 1), (0, 1), (0, 1), range(base))}
            for row in rows:
                a, d, e, rho = row
                for output in range(2*base-1):
                    raw_edges = {(x, target) for f in (0, 1) if 0 <= rho-e+f < base
                                 for x, target in integer_columns(base, (a, d, e, f, rho-e+f), output)}
                    expected = {(x, normalized(target)) for x, target in raw_edges}
                    self.assertEqual(set(normalized_inverse(base, row, output)), expected)
                    for x, target in expected:
                        A, D, E, following = target
                        whole_fiber = {(A, D, E, F, following-E+F) for F in (0, 1)
                                       if 0 <= following-E+F < base}
                        actual = {raw for symbol, raw in raw_edges if symbol == x and normalized(raw) == target}
                        self.assertEqual(actual, whole_fiber)
            integer_columns.cache_clear()
            normalized_inverse.cache_clear()

    def test_two_step_discrepancy_including_endpoint_terms(self):
        record = pulse_tail_control(887)
        base, m = 887, 443
        critical = record['critical_phases'][0]
        for index in range(len(record['columns'])-1):
            layer = record['layers'][index]
            if (layer['phase']-critical) % 2:
                continue
            r, d = layer['reference'][2], layer['reference'][1]
            target = record['layers'][index+2]
            r2, d2 = target['reference'][2], target['reference'][1]
            for row in layer['states']:
                for y in record['columns'][index]['outputs']:
                    for _, middle in normalized_inverse(base, tuple(row), y):
                        z = (middle[3]+row[3]-y)//(base+1)
                        for y2 in record['columns'][index+1]['outputs']:
                            for _, final in normalized_inverse(base, middle, y2):
                                z2 = (final[3]+middle[3]-y2)//(base+1)
                                lhs = (final[3]-r2-d2)-(row[3]-r-d)
                                self.assertEqual((lhs-(4*d-2+2*(z2-z))) % m, 0)

    def test_endpoint_exchange_and_input_validation(self):
        self.assertEqual(endpoint_exchange(887, -1), 887)
        self.assertEqual(endpoint_exchange(887, 887), -1)
        self.assertIsNone(endpoint_exchange(887, 888))
        with self.assertRaises(ValueError):
            seed_case(5)
        with self.assertRaises(ValueError):
            pulse_tail_control(767)


if __name__ == '__main__':
    unittest.main()
