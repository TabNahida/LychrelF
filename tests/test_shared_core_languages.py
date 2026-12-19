"""Checks that shared-language certificates are stronger than finite fitting."""

from copy import deepcopy
import gzip
import json
from math import comb
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))
from validate_shared_core_languages import check_row


class SharedCoreLanguageTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with gzip.open(ROOT/"results/shared_core_languages.json.gz", "rt", encoding="utf-8") as stream:
            cls.rows = {row["base"]: row for row in json.load(stream)["rows"]}

    def test_base_26_complete_certificate(self):
        result = check_row(self.rows[26])
        self.assertEqual(result["polynomial_identities_checked"], 18)
        self.assertEqual(result["minimum_core_width"], 3)

    def test_coefficient_beyond_discovery_window_is_rejected(self):
        row = deepcopy(self.rows[26])
        state = next(s for s in row["states"] if s["useful"])
        state["inner_numerator"][str(row["coefficient_discovery_bound"]+100)] = 1
        with self.assertRaises(AssertionError):
            check_row(row)

    def test_changed_center_acceptance_is_rejected(self):
        row = deepcopy(self.rows[26])
        edge = next(edge for state in row["states"] for edge in state["edges"])
        edge[3] = not edge[3]
        with self.assertRaises(AssertionError):
            check_row(row)

    def test_formula_is_not_universal(self):
        for base, width, actual, proposed in ((50, 17, 2, 1), (1286, 33, 12, 11)):
            row = self.rows[base]
            offset, gap = width-row["minimum_core_width"], row["gap"]
            formula = sum(comb(offset-(gap-1)*j, j) for j in range(offset//gap+1))
            self.assertEqual(row["first_failure_of_proposed_shared_formula"], width)
            self.assertEqual((row["width_counts"][width], formula), (actual, proposed))


if __name__ == "__main__":
    unittest.main()
