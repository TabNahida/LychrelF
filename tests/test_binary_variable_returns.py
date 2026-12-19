import copy
import importlib.util
import json
from pathlib import Path
import unittest

from lychrelf.binary_variable_returns import (
    actual_gap_pair, build_certificate, image, loop_closure, variable_controls,
    variable_lifts, zero_gap_profile,
)

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location(
    "variable_returns_validator", ROOT / "scripts/validate_binary_variable_returns.py")
VALIDATOR = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(VALIDATOR)


class BinaryVariableReturnTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = json.loads(json.dumps(build_certificate()))

    def test_complete_independent_audit(self):
        report = VALIDATOR.check_certificate(self.certificate, check_hashes=False)
        self.assertEqual(report["actual_integer_gap_pair_cases_checked"], 1533)
        self.assertEqual(report["projection_samples_checked"], 63)

    def test_reflexive_closure_keeps_zero_and_arbitrarily_many_loops(self):
        prefix, loop, _ = variable_controls()
        for width in range(1, 4):
            initial = image(width, {(0, 0)}, prefix)
            table = {}
            closure = loop_closure(width, initial, table, 1000)
            cumulative, current = set(initial), set(initial)
            # A finite graph on 2**(2*width) vertices needs no longer
            # simple path to reach every vertex in its transitive closure.
            for _ in range(1 << (2 * width)):
                current = image(width, current, loop)
                cumulative.update(current)
            self.assertEqual(closure, cumulative)
            self.assertTrue(initial <= closure)

    def test_actual_reset_and_loop_are_distinct_with_width_retained(self):
        loop = actual_gap_pair(1, 1)
        self.assertEqual((loop["kind"], loop["middle"], loop["middle_width"]),
                         ("loop", 3, 2))
        reset = actual_gap_pair(loop["middle"], loop["middle_width"])
        self.assertEqual((reset["kind"], reset["middle"], reset["middle_width"]),
                         ("reset", 0, 3))
        self.assertEqual(actual_gap_pair(0, 0), {"kind": "first_carry_failure"})
        with self.assertRaises(ValueError):
            actual_gap_pair(4, 2)

    def test_caps_remain_explicitly_incomplete(self):
        for result in (variable_lifts(candidate_cap=1), variable_lifts(loop_state_cap=1),
                       variable_lifts(maximum_width=2)):
            self.assertTrue(result["status"].endswith("incomplete"))
            self.assertIsNotNone(result["frontier"])
        profile = zero_gap_profile(13)
        self.assertEqual(profile["status"], "loop_state_cap_incomplete")
        self.assertNotIn("first_accepted_gap", profile)

    def test_missing_branch_and_broken_symbolic_domain_are_rejected(self):
        _, loop, _ = VALIDATOR.reference_parts()[0]
        table = copy.deepcopy(self.certificate["variable_lifts"]["layers"][0]["loop_table"])
        next(row for row in table if row["targets"])["targets"].pop()
        with self.assertRaises(AssertionError):
            VALIDATOR.unpack_and_check_table(1, table, loop)
        residues = copy.deepcopy(self.certificate["symbolic_residues"])
        residues[0]["minimum_s"] -= 1
        with self.assertRaises(AssertionError):
            VALIDATOR.check_symbolic_residues(residues)


if __name__ == "__main__":
    unittest.main()
