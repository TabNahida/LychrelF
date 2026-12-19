"""Finite-center closure, parity, literal replay, and claim mutations."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.odd_interval_centers import close_control, symbolic_centers
from scripts.validate_odd_interval_centers import (
    check_symbolic, read_prior, verify, verify_control,
)

ROOT = Path(__file__).resolve().parents[1]


class OddIntervalCentersTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.prior = read_prior()
        cls.by_base = {row['base']: row for row in cls.prior['controls']}
        cls.saved = json.loads(gzip.decompress(
            (ROOT/'results/odd_interval_centers_certificate.json.gz').read_bytes()))

    def test_symbolic_centers_without_parameter_cutoff(self):
        data = symbolic_centers()
        self.assertEqual(check_symbolic(data), 6)
        data['odd_source_cases'][1]['source_middle_coefficients'][0] += 1
        with self.assertRaises(AssertionError):
            check_symbolic(data)

    def test_two_maps_close_every_selected_control(self):
        for base, count, even in ((9, 1, 1), (51, 16, 8), (65, 4, 4),
                                  (75, 25, 13), (767, 3, 2), (2555, 10, 5)):
            prior = self.by_base[base]
            row = close_control(prior)
            self.assertEqual(verify_control(row, prior), (count, even, count-1))

    def test_maximum_2555_interval_has_exact_minimum_337(self):
        row = close_control(self.by_base[2555])['patterns'][-1]
        self.assertEqual(row['interval_lengths'], [9])
        self.assertEqual(row['minimum_initial_width'], 337)
        self.assertEqual(row['first_entry_time'], 2)
        self.assertIsNone(row['even_width_witness'])

    def test_mutations_of_centers_widths_paths_and_digits_are_rejected(self):
        original = close_control(self.by_base[51])
        for change in ('center', 'width', 'carry', 'digit', 'omit', 'parity'):
            data = deepcopy(original)
            row = data['patterns'][1]
            if change == 'center': row['odd_source_middle'] += 1
            elif change == 'width': row['minimum_initial_width'] -= 1
            elif change == 'carry': row['source_carries'][-1][-1] += 1
            elif change == 'digit': row['odd_width_witness'][2]['middle'] += 1
            elif change == 'omit': data['patterns'].pop()
            else: row['parity'] ^= 1
            with self.assertRaises(AssertionError): verify_control(data, self.by_base[51])

    def test_temporal_and_infinite_overclaims_are_rejected(self):
        for flag in ('uniform_temporal_entry_bound_asserted', 'arbitrary_Q_termination_asserted',
                     'infinite_finite_center_orbit_asserted', 'ordinary_lychrel_existence_asserted'):
            data = dict(self.saved)
            data[flag] = True
            with self.assertRaises(AssertionError): verify(data, bindings=False, previous=self.prior)

    def test_missing_family_or_control_is_rejected(self):
        for key in ('unbounded_family_controls', 'controls'):
            data = dict(self.saved)
            data[key] = self.saved[key][:-1]
            with self.assertRaises(AssertionError): verify(data, bindings=False, previous=self.prior)


if __name__ == '__main__':
    unittest.main()
