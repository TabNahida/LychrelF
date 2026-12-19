"""Corruption controls for the independently checked mixed-cycle proof."""

from copy import deepcopy
import gzip
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))

from validate_mixed_carry_words import check_edge_case, check_order_witness, reconstruct_inventory


class MixedCarryWordTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        audit = json.loads(gzip.decompress((ROOT/"results/mixed_carry_words_audit.json.gz").read_bytes()))
        cls.success = next(row for row in audit["edge_cases"] if "output" in row)
        cls.failure = next(row for row in audit["edge_cases"] if "failure" in row)
        cls.report = json.loads((ROOT/"results/mixed_carry_words.json").read_text())
        cls.source = json.loads((ROOT/"results/parametric_core_layers_width15.json").read_text())

    def test_success_and_failure_domains(self):
        self.assertIsNotNone(check_edge_case(self.success)[1])
        self.assertIsNone(check_edge_case(self.failure)[1])

    def test_changed_output_digit_is_rejected(self):
        damaged = deepcopy(self.success)
        damaged["output"]["state"]["low_digit"][1] += 1
        with self.assertRaises(AssertionError):
            check_edge_case(damaged)

    def test_changed_base_domain_is_rejected(self):
        damaged = deepcopy(self.success)
        damaged["output"]["domain"]["minimum_base"] += 4
        with self.assertRaises(AssertionError):
            check_edge_case(damaged)

    def test_missing_simple_cycle_is_rejected(self):
        damaged = deepcopy(self.report)
        damaged["catalogue"]["simple_cycles"].pop()
        with self.assertRaises(AssertionError):
            reconstruct_inventory(damaged, self.source)

    def test_changed_order_difference_is_rejected(self):
        check_order_witness(self.report)
        damaged = deepcopy(self.report)
        damaged["order_dependence_witness"]["AB_minus_BA"][0][2] = "0"
        with self.assertRaises(AssertionError):
            check_order_witness(damaged)


if __name__ == "__main__":
    unittest.main()
