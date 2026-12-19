"""Exact bounds, inverse boundaries, and finite-certificate corruption tests."""

from copy import deepcopy
from pathlib import Path
import json
import unittest

from lychrelf.core_base_bounds import (
    maximum_possible_core_base, minimum_width_from_base_size, strict_core_base_bound,
)
from scripts.validate_core_base_bounds import check_path, check_quadratics, check_translation

ROOT = Path(__file__).resolve().parents[1]


class CoreBaseBoundTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((ROOT / "results/quantitative_core_base_bounds.json").read_text())
        cls.paths = json.loads((ROOT / "results/parametric_core_bases_width11.json").read_text())["accepting_paths"]

    def test_inverse_at_each_residue_boundary(self):
        for width in (1, 2, 3, 8, 11, 12, 32, 64, 256):
            upper = maximum_possible_core_base(width)
            self.assertEqual(upper % 4, 2)
            self.assertEqual(minimum_width_from_base_size(upper), width)
            self.assertEqual(minimum_width_from_base_size(upper + 4), width + 1)
            self.assertLess(upper, strict_core_base_bound(width))

    def test_large_exact_inverse_without_floating_point(self):
        for base, width in ((10**6+2, 13), (10**12+2, 32), (2**64+2, 55), (2**256+2, 245)):
            self.assertEqual(minimum_width_from_base_size(base), width)
        for base in (3, 4, 9, 12, 16):
            self.assertIsNone(minimum_width_from_base_size(base))

    def test_full_finite_translation_and_quadratic_controls(self):
        check_translation(self.data["translation_certificate"])
        check_quadratics(self.data["quadratic_identities"])
        corrupted = deepcopy(self.data["translation_certificate"])
        corrupted["assignments"][0]["D"] += 1
        with self.assertRaises(AssertionError):
            check_translation(corrupted)
        corrupted = deepcopy(self.data["translation_certificate"])
        corrupted["assignments"].pop()
        with self.assertRaises(AssertionError):
            check_translation(corrupted)

    def test_center_denominator_corruption_is_rejected(self):
        for parity in ("odd", "even"):
            row = next(r for r in self.data["saved_accepting_paths"] if r["center_parity"] == parity)
            index = row["path_index"]
            check_path(row, self.paths[index], index)
            corrupted = deepcopy(row)
            corrupted["center_denominator_exponent"] += 1
            with self.assertRaises(AssertionError):
                check_path(corrupted, self.paths[index], index)

    def test_invalid_domain_arguments(self):
        for value in (True, 0, -1, 1.5):
            with self.assertRaises(ValueError):
                maximum_possible_core_base(value)
        for value in (False, 0, 1, 2.5):
            with self.assertRaises(ValueError):
                minimum_width_from_base_size(value)


if __name__ == "__main__":
    unittest.main()
