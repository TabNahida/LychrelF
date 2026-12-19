"""Independent carry census and mutation controls for normalized interfaces."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest

from scripts.validate_base122_carry_normal_form import (
    CERTIFICATE, check_bindings, check_scope, raw_columns, validate,
    verify_columns, verify_exterior, verify_monotone_rounds, verify_rank_witness,
)

ROOT = Path(__file__).resolve().parents[1]


class CarryNormalFormTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
        cls.rows = raw_columns()

    def test_complete_independent_reconstruction(self):
        report = validate(self.data, bindings=False)
        self.assertEqual(report['complete_raw_columns'], 474336)
        self.assertEqual(report['exceptional_columns'], 1952)
        self.assertEqual(report['exterior_cyclic_symbols'], 105)
        self.assertEqual(report['exterior_cyclic_labelled_arcs'], 400)
        self.assertEqual(report['additive_conservation_real_nullity'], 2)
        self.assertEqual(report['monotone_common_row_class_size'], 1932)
        self.assertEqual(report['normalized_pending_digit'], 'r=k+e-f')

    def test_missing_raw_column_rejected(self):
        data = dict(self.data, complete_raw_columns=self.data['complete_raw_columns'][:-1])
        with self.assertRaises(AssertionError):
            verify_columns(data)

    def test_changed_raw_digit_rejected(self):
        rows = list(self.data['complete_raw_columns'])
        rows[0] = list(rows[0])
        rows[0][3] ^= 1
        with self.assertRaises(AssertionError):
            verify_columns(dict(self.data, complete_raw_columns=rows))

    def test_omitted_exception_rejected(self):
        with self.assertRaises(AssertionError):
            verify_columns(dict(self.data,
                exception_column_indices=self.data['exception_column_indices'][:-1]))

    def test_wrong_exception_type_rejected(self):
        counts = deepcopy(self.data['exception_counts'])
        counts[0][1] = True
        with self.assertRaises(AssertionError):
            verify_columns(dict(self.data, exception_counts=counts))

    def test_missing_exterior_root_column_rejected(self):
        with self.assertRaises(AssertionError):
            verify_exterior(dict(self.data,
                exterior_column_indices=self.data['exterior_column_indices'][:-1]), self.rows)

    def test_missing_cyclic_symbol_rejected(self):
        with self.assertRaises(AssertionError):
            verify_exterior(dict(self.data,
                exterior_cyclic_symbols=self.data['exterior_cyclic_symbols'][:-1]), self.rows)

    def test_missing_carry_label_rejected(self):
        with self.assertRaises(AssertionError):
            verify_exterior(dict(self.data,
                exterior_cyclic_column_indices=self.data['exterior_cyclic_column_indices'][:-1]), self.rows)

    def test_truncated_rank_minor_rejected(self):
        with self.assertRaises(AssertionError):
            verify_rank_witness(self.data['additive_conservation_witness_indices'][:-1], self.rows)

    def test_dependent_rank_minor_rejected(self):
        witness = list(self.data['additive_conservation_witness_indices'])
        witness[-1] = witness[-2]
        with self.assertRaises(AssertionError):
            verify_rank_witness(witness, self.rows)

    def test_changed_monotone_partition_rejected(self):
        rounds = deepcopy(self.data['monotone_equality_rounds'])
        rounds[0]['row_classes'][147] = 1951
        with self.assertRaises(AssertionError):
            verify_monotone_rounds(rounds, self.rows)

    def test_truncated_equality_propagation_rejected(self):
        with self.assertRaises(AssertionError):
            verify_monotone_rounds(self.data['monotone_equality_rounds'][:-1], self.rows)

    def test_wrong_normalization_or_scope_rejected(self):
        changes = {
            'normalized_pending_digit': 'r=k-e+f',
            'normalized_output_identity': 'y=242-r-r_next',
            'exceptional_source_alphabet': [60,182],
            'exterior_recurrence': 'z_next=113-2*z+122*f-D',
            'exterior_next_normalized_pending': 'r_next=113-z_next',
            'exterior_cycle_requires_all_phases_in_broad_domain': False,
            'exterior_cycle_applies_to_every_positive_temporal_period': False,
            'additive_conservation_rank': 2194,
            'additive_conservation_scope': 'all context-dependent invariants',
            'monotone_potential_scope': 'all potentials on correlated phase tuples',
            'naive_transfer_maximum_spectral_magnitude': [2,3],
        }
        for key, value in changes.items():
            with self.subTest(key=key), self.assertRaises(AssertionError):
                check_scope(dict(self.data, **{key: value}))

    def test_overclaims_rejected(self):
        for key in ('finite_center_acceptance_inferred',
                    'arbitrary_period_spatial_extension_asserted',
                    'all_period_periodic_limits_excluded',
                    'all_width_termination_asserted',
                    'ordinary_lychrel_existence_asserted',
                    'context_dependent_potentials_excluded',
                    'naive_uniform_contraction_asserted'):
            with self.subTest(key=key), self.assertRaises(AssertionError):
                check_scope(dict(self.data, **{key: True}))

    def test_changed_source_hash_rejected(self):
        hashes = dict(self.data['source_hashes'])
        hashes['scripts/validate_base122_carry_normal_form.py'] = '0'*64
        with self.assertRaises(AssertionError):
            check_bindings(dict(self.data, source_hashes=hashes))


if __name__ == '__main__':
    unittest.main()
