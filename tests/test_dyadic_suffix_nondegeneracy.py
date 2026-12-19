"""Regression checks for the all-length carry-potential argument."""

from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
SPEC = spec_from_file_location("independent_suffix_conic", ROOT/"scripts/validate_dyadic_suffix_nondegeneracy.py")
VERIFIER = module_from_spec(SPEC)
SPEC.loader.exec_module(VERIFIER)


class SuffixNondegeneracyTests(unittest.TestCase):
    def test_original_columns_cover_all_carry_transitions(self):
        counts = VERIFIER.verify_local_identities()
        self.assertEqual(counts, {"all_carry_edges": 65536, "odd_terminals": 64, "even_terminals": 1024})

    def test_all_length_induction_identities(self):
        VERIFIER.verify_symbolic_inductions()

    def test_short_raw_column_controls_and_missing_carry_constraint(self):
        controls = VERIFIER.finite_controls()
        self.assertEqual(controls["total_actual_center_forms"], 17477)
        form = controls["abstract_zero_conic_counterexample"]
        self.assertEqual(VERIFIER.conic(form)[-1], 0)
        self.assertNotEqual(sum(form[2:]) % 3, 0)

    def test_zero_edge_odd_center_and_undefined_even_center(self):
        form = VERIFIER.odd_center(VERIFIER.INITIAL)
        self.assertEqual(form, (-1, 4, -2, 2))
        self.assertEqual(VERIFIER.conic(form)[-1], -180000)
        with self.assertRaises(AssertionError):
            VERIFIER.even_center(VERIFIER.INITIAL, (1, 0, 0, 0, 0, 0, 0, 0))


if __name__ == "__main__":
    unittest.main()
