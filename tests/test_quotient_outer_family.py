"""Independent arithmetic and completeness checks for the quotient family."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from lychrelf.quotient_outer_bases import family_parameters, inverse_three_certificate
from probe_quotient_outer_family import core_probe
from validate_quotient_outer_family import audit_graph, audit_outer


class QuotientOuterFamilyTests(unittest.TestCase):
    def test_large_index_proof_premises_and_domain(self):
        for index in (0, 1, 2, 10, 100):
            data = inverse_three_certificate(index)
            self.assertEqual((13 * (2 * data["base"] + 7) + 1) // 3,
                             1 << data["minimum_outer_width"])
            if index:
                self.assertEqual(data["base"] % 128, 26)
        for invalid in (-1, True, 1.5):
            with self.assertRaises(ValueError): family_parameters(invalid)

    def test_complete_symbolic_rejection_and_missing_branch(self):
        data = json.loads((ROOT / "results/quotient_core_obstruction.json").read_text())
        checked = audit_graph(data)
        self.assertEqual(checked["all_carry_assignments_checked"], 12288)
        damaged = deepcopy(data)
        damaged["states"][0]["edges"].pop()
        with self.assertRaises(AssertionError): audit_graph(damaged)

    def test_outer_equations_and_corrupted_word(self):
        data = json.loads((ROOT / "results/quotient_outer_family.json").read_text())
        self.assertEqual(audit_outer(data)["original_outer_equations"], 28)
        damaged = deepcopy(data)
        damaged["outer_samples"][1]["scalar_construction"]["shortest_U_digits"][3] += 1
        with self.assertRaises(AssertionError): audit_outer(damaged)

    def test_core_positive_control_and_incomplete_cap(self):
        positive = core_probe(26)
        self.assertEqual(positive["status"], "positive_minimum_width")
        self.assertEqual(positive["minimum_core_width"], 3)
        capped = core_probe(120986, state_cap=4)
        self.assertEqual(capped["status"], "state_cap_incomplete")
        self.assertNotIn("witness", capped)


if __name__ == "__main__":
    unittest.main()
