"""Integrity checks for the all-parameter shell certificate and its samples."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from validate_base146_context_shells import check


class Base146ContextShellTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((ROOT / "results/base146_context_shell_families.json").read_text())

    def test_exact_obligations_and_all_saved_full_words(self):
        report = check(self.data)
        self.assertEqual(report["ordinary_column_transitions_checked"], 60)
        self.assertEqual(report["first_seed_digits"], 180)

    def test_context_phase_corruption_is_rejected(self):
        data = deepcopy(self.data)
        data["context_phase_pairs"][2][0][3] += 1
        with self.assertRaises(AssertionError):
            check(data)

    def test_full_phase_and_successor_corruptions_are_rejected(self):
        for successor in (False, True):
            data = deepcopy(self.data)
            sample = data["samples"][-1]
            word = sample["successor_seed_most_first"] if successor else sample["phase_words_most_first"][2]
            word[85] = (word[85]+1) % 146
            with self.assertRaises(AssertionError):
                check(data)

    def test_incomplete_grid_and_wrong_seed_encoding_are_rejected(self):
        for missing in (False, True):
            data = deepcopy(self.data)
            if missing:
                data["samples"].pop()
            else:
                data["first_seed"]["decimal_value"] = str(int(data["first_seed"]["decimal_value"])+1)
            with self.assertRaises(AssertionError):
                check(data)


if __name__ == "__main__":
    unittest.main()
