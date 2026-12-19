"""Regression controls for exact symbolic domains and the new positive family."""

import copy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))
sys.set_int_max_str_digits(0)

from parametric_core_bases import Domain, starts, transitions as exhaustive
from parametric_core_recurrence import transitions
from validate_parametric_core_layers import audit_layers, audit_paths
from validate_parametric_shell_family import verify_family


class ParametricCoreLayerTests(unittest.TestCase):
    def test_exact_domains_include_extreme_singletons(self):
        domains = [Domain(), Domain().bounded(lower=26, upper=26),
                   Domain().bounded(lower=2, upper=98), Domain(2, 16, 18, None)]
        for state in starts():
            for domain in domains:
                with self.subTest(state=state, domain=domain):
                    self.assertEqual(set(transitions(state, domain)), set(exhaustive(state, domain)))

    def test_all_saved_positive_paths_and_corrupted_word(self):
        data = json.loads((ROOT/"results/parametric_core_layers_width15.json").read_text())
        self.assertEqual(audit_paths(data)["accepted_paths"], 180)
        damaged = copy.deepcopy(data)
        damaged["accepting_paths"][0]["integer_witness"]["digits_most_first"][0] ^= 1
        with self.assertRaises(AssertionError):
            audit_paths(damaged)

    def test_invalid_frontier_certificate_rejected_before_expansion(self):
        data = json.loads((ROOT/"results/parametric_core_layers_width15.json").read_text())
        data["layers"][0]["frontier_sha256"] = "0"*64
        with self.assertRaises(AssertionError):
            audit_layers(data)

    def test_literal_family_and_corrupted_outer_word(self):
        data = json.loads((ROOT/"results/parametric_discovered_shell_family.json").read_text())
        self.assertEqual(verify_family(data)["seed_digits"], 9008)
        data["family"]["outer_digits_most_first"]["U"][15] ^= 1
        with self.assertRaises(AssertionError):
            verify_family(data)


if __name__ == "__main__":
    unittest.main()
