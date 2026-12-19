"""Uniform interval shapes, complete projections, and theorem scope controls."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import sys
import unittest
from lychrelf.odd_interval_pulses import control, interval_patterns, symbolic_certificate, valuation_two
from scripts.validate_odd_interval_pulses import verify, verify_control, verify_symbolic

ROOT = Path(__file__).resolve().parents[1]
sys.setrecursionlimit(30000)


def saved(value): return json.loads(json.dumps(value))


class OddIntervalPulsesTests(unittest.TestCase):
    def test_unbounded_mode_and_construction_obligations(self):
        data = symbolic_certificate()
        self.assertEqual(verify_symbolic(data), 758)
        for group, field in (('mode_cases', 'target_mode'), ('construction_cases', 'excluded_systems')):
            bad = deepcopy(data)
            bad[group][0][field] = 'incorrect'
            with self.assertRaises(AssertionError): verify_symbolic(bad)

    def test_complete_odd_half_projection(self):
        for base, count in ((51, 16), (75, 25), (147, 4), (767, 3), (1691, 36), (2555, 10)):
            data = saved(control(base))
            self.assertEqual(verify_control(data), count)
            self.assertEqual(data['projected_word_count'], count)

    def test_even_half_reduces_to_isolated_pulses(self):
        for base in (9, 65, 173):
            data = saved(control(base))
            self.assertEqual(data['valuation_b_plus_5'], 1)
            self.assertEqual(verify_control(data), 2**len(data['critical_sites']))

    def test_two_symbol_boundary_changes_per_interval(self):
        data = interval_patterns(51)
        stationary = data['patterns'][0]['intermediate_word']
        row = next(row for row in data['patterns'] if row['interval_lengths'] == (3, 0))
        self.assertEqual([(i, h) for i, h in enumerate(row['heights']) if h], [(7, 1), (8, -1), (9, 1)])
        self.assertEqual([i for i, (a, b) in enumerate(zip(row['intermediate_word'], stationary)) if a != b], [6, 9])
        for row in data['patterns']:
            self.assertEqual(sum(a != b for a, b in zip(row['intermediate_word'], stationary)),
                             2*sum(size > 0 for size in row['interval_lengths']))

    def test_missing_interval_path_and_projection_are_rejected(self):
        original = saved(control(51))
        for mutation in ('omit', 'carry', 'edge', 'valuation'):
            data = deepcopy(original)
            if mutation == 'omit': data['patterns'].pop()
            elif mutation == 'carry': data['patterns'][3]['predecessor_carries'][8][4] += 1
            elif mutation == 'edge': data['projected_nodes'][-1][0][0] += 1
            else: data['valuation_b_plus_5'] -= 1
            with self.assertRaises(AssertionError): verify_control(data)

    def test_invalid_domains(self):
        for base in (True, 3, 5, 7, 10, 17):
            with self.assertRaises(ValueError): interval_patterns(base)
        for value in (False, 0, -2, 1.5):
            with self.assertRaises(ValueError): valuation_two(value)

    def test_finite_center_or_uniform_entry_claim_is_rejected(self):
        path = ROOT/'results/odd_interval_pulses_certificate.json.gz'
        self.assertTrue(path.exists(), 'generate the certificate before running these tests')
        data = json.loads(gzip.decompress(path.read_bytes()))
        for flag in ('finite_center_realizability_asserted', 'uniform_temporal_entry_bound_asserted',
                     'arbitrary_Q_termination_asserted', 'ordinary_lychrel_existence_asserted'):
            bad = dict(data)
            bad[flag] = True
            with self.assertRaises(AssertionError): verify(bad, bindings=False)


if __name__ == '__main__': unittest.main()
