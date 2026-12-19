"""Scalar controls for accepted finite-history carry counterexamples."""

import copy
import importlib.util
import json
from pathlib import Path
import unittest

from lychrelf.raw_plateau_completion import completion_problem

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location(
    "completion_validator", ROOT / "scripts/validate_raw_plateau_completion.py")
VALIDATOR = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(VALIDATOR)


class RawPlateauCompletionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads((ROOT / "results/raw_plateau_completion.json").read_text())

    def test_finite_chains_prove_opposite_drive_window_obstruction(self):
        rows = VALIDATOR.audit_report(self.report)
        self.assertEqual(sum(row["raw_maps_verified"] for row in rows), 22)
        self.assertEqual({row["first_decisive_inner_depth"] for row in rows}, {3})
        self.assertEqual({row["next_compressed_low_digit"] for row in rows}, {1629, 1630})

    def test_corrupted_predecessor_is_rejected(self):
        witness = copy.deepcopy(self.report["witnesses"][0])
        witness["chain_least_first"][3][4] ^= 1
        with self.assertRaises(AssertionError):
            VALIDATOR.validate_witness(witness)

    def test_leading_zeros_are_part_of_the_certificate(self):
        witness = copy.deepcopy(self.report["witnesses"][0])
        phase = next(i for i, word in enumerate(witness["chain_least_first"]) if word[-1] == 0)
        witness["chain_least_first"][phase].pop()
        with self.assertRaises(AssertionError):
            VALIDATOR.validate_witness(witness)

    def test_wrong_drive_is_rejected(self):
        witness = copy.deepcopy(self.report["witnesses"][0])
        witness["drive_requested"] = 0
        with self.assertRaises(AssertionError):
            VALIDATOR.validate_witness(witness)

    def test_emitted_formula_hashes_match_saved_queries(self):
        from hashlib import sha256
        for witness in self.report["witnesses"]:
            problem = completion_problem(
                witness["base"], witness["raw_predecessor_depth"], witness["input_width"],
                decision_depth=witness["decision_depth"], drive=witness["drive_requested"],
                fixed_digits=witness["fixed_final_digits"], timeout_ms=witness["solver_timeout_ms"])
            self.assertEqual(sha256(problem["smt2"].encode()).hexdigest(), witness["formula_sha256"])
            self.assertGreater(2 ** problem["bit_width"], 2 * witness["base"] - 1)


if __name__ == "__main__":
    unittest.main()
