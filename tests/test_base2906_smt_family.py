"""Controls for the newly discovered base and its exact proof certificates."""

import copy
import ctypes.util
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))
from lychrelf.bounded_core_smt import core_problem, solve
from validate_bounded_core_smt import validate_metadata, validate_model
from validate_base2906_family import check_family


class Base2906FamilyTests(unittest.TestCase):
    def test_saved_discovery_and_corrupted_model(self):
        data = json.loads((ROOT/"results/bounded_core_smt_initial_exploration.json").read_text())
        row = next(r for r in data["rows"] if r["status"] == "sat")
        self.assertEqual(validate_model(row)["base"], 2906)
        row = copy.deepcopy(row)
        row["words_least_first"][1][-1] ^= 1
        with self.assertRaises(AssertionError):
            validate_model(row)

    def test_query_metadata_is_bound_to_the_model(self):
        data = json.loads((ROOT/"results/bounded_core_smt_initial_exploration.json").read_text())
        original = next(r for r in data["rows"] if r["status"] == "sat")
        for key, wrong in (("fixed_base", 26), ("minimum_base", 26),
                           ("arithmetic", "bitvector"), ("bit_width", 99),
                           ("strict_analytic_base_bound", 99999999),
                           ("excluded_bases", []), ("timeout_ms", 1)):
            with self.subTest(field=key):
                row = copy.deepcopy(original)
                row[key] = wrong
                with self.assertRaises(AssertionError):
                    validate_metadata(row)
        row = copy.deepcopy(original)
        row["fixed_base"] = row["specification"]["fixed_base"] = 26
        with self.assertRaises(AssertionError):
            validate_model(row)

    def test_family_and_corrupted_outer_digit(self):
        sys.set_int_max_str_digits(0)
        data = json.loads((ROOT/"results/base2906_shell_family.json").read_text())
        self.assertEqual(check_family(data)["seed_digits"], 3740)
        data["family"]["outer_digits_most_first"]["U"][12] ^= 1
        with self.assertRaises(AssertionError):
            check_family(data)

    def test_finite_search_domains(self):
        for kwargs in ({"width": 0}, {"width": True}, {"width": 3, "maximum_base": 336},
                       {"width": 3, "fixed_base": 500}, {"width": 3, "minimum_base": 1}):
            with self.assertRaises(ValueError):
                core_problem(**kwargs)

    @unittest.skipUnless(ctypes.util.find_library("z3"), "optional system libz3 unavailable")
    def test_fixed_base_controls_and_nonaliasing_exclusions(self):
        for arithmetic in ("integer", "bitvector"):
            problem = core_problem(3, fixed_base=26, arithmetic=arithmetic, excluded_bases=[(1<<11)+26], timeout_ms=3000)
            model = solve(problem)
            self.assertEqual(model["status"], "sat")
            self.assertEqual(validate_model(model)["base"], 26)
            rejected = solve(core_problem(3, fixed_base=26, excluded_bases=[26], arithmetic=arithmetic, timeout_ms=3000))
            self.assertEqual(rejected["status"], "unsat")


if __name__ == "__main__":
    unittest.main()
