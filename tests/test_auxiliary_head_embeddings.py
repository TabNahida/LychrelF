"""Boundary, exact transport, and independent certificate rejection checks."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.auxiliary_head_embeddings import (
    family, head_constants, reverse, step, wrap, critical_step, raw_core_step)
from scripts.validate_auxiliary_head_embeddings import (
    check_family, check_census, constants, symbolic_checks, validate)

ROOT = Path(__file__).resolve().parents[1]


class HeadEmbeddingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress(
            (ROOT/'results/auxiliary_head_embeddings_certificate.json.gz').read_bytes()))

    def test_independent_certificate(self):
        report = validate(self.data)
        self.assertEqual(report['ternary_all_width_lifetime_upper_bound'], 8)
        self.assertEqual(report['ternary_literal_inputs'], 29524)

    def test_symbolic_column_identities(self):
        self.assertEqual(symbolic_checks()['unbounded_affine_column_identities'], 20)

    def test_critical_core_empty_boundaries(self):
        self.assertEqual(raw_core_step(0,0,2),(1,1))
        self.assertEqual(critical_step(1,1,2),(3,2))
        self.assertIsNone(raw_core_step(0,0,4))
        self.assertIsNone(critical_step(3,1,4))
        self.assertIsNone(critical_step(0,0,4))

    def test_empty_center_and_all_splits(self):
        for index in (2,3,4):
            row = family(index)
            b, k = row['base'], row['constants']
            self.assertEqual(step(0,0,b,'Q'), (1,1))
            for split in ('fixed','low','high'):
                self.assertEqual(step(*wrap(0,0,b,k,split),b,'P'), wrap(1,1,b,k))

    def test_inner_domain_failure_is_not_outer_failure(self):
        k = head_constants(3,[1])
        self.assertIsNone(step(2,1,3,'Q'))
        self.assertIsNotNone(step(*wrap(2,1,3,k),3,'P'))

    def test_nonempty_ternary_trace_transport(self):
        center = (315,9)
        k = head_constants(3,[1])
        outer = wrap(*center,3,k)
        count = 0
        while (following := step(*center,3,'Q')) is not None:
            outer = step(*outer,3,'P')
            center = following
            count += 1
            self.assertEqual(outer,wrap(*center,3,k))
        self.assertEqual(count,6)
        self.assertIsNotNone(step(*outer,3,'P'))

    def test_corrupted_carry_path(self):
        row = deepcopy(self.data['family_cases'][0])
        row['states'][1][0] ^= 1
        with self.assertRaises(AssertionError):
            check_family(row)

    def test_corrupted_literal_head(self):
        row = deepcopy(self.data['family_cases'][1])
        row['constants']['D'] += 1
        with self.assertRaises(AssertionError):
            check_family(row)

    def test_false_no_head_and_false_minimality(self):
        row = deepcopy(next(r for r in self.data['stationary_head_census'] if r['base']==26))
        row['head_found'] = False
        with self.assertRaises(AssertionError):
            check_census(row)
        row['head_found'] = True
        row['minimal_pair_count_in_stationary_root_relation'] += 1
        with self.assertRaises(AssertionError):
            check_census(row)

    def test_scope_extensions_rejected(self):
        for key in ('source_domain_equivalence_asserted', 'ordinary_lychrel_existence_asserted',
                    'one_fixed_finite_seed_infinite_survival_asserted'):
            data = deepcopy(self.data)
            data[key] = True
            with self.assertRaises(AssertionError):
                validate(data,literals=False,hashes=False)

    def test_invalid_parameters(self):
        for index in (True,0,1,2.5):
            with self.assertRaises(ValueError):
                family(index)
        with self.assertRaises(ValueError):
            step(0,0,3,'ordinary')
        with self.assertRaises(ValueError):
            reverse(3,1,3)
        self.assertEqual(constants(3,[1])['D'],0)


if __name__ == '__main__':
    unittest.main()
