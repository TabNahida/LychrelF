"""Negative controls for exact graph compression, beyond count matching."""

from copy import deepcopy
import gzip
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))
from certify_shared_core_grammar import certify


class SharedCoreGrammarTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        data = json.loads(gzip.decompress((ROOT/"results/shared_core_languages.json.gz").read_bytes()))
        cls.source = next(row for row in data["rows"] if row["base"] == 26)

    def test_original_skeleton(self):
        report = certify(self.source)
        self.assertEqual(len(report["compressed_paths"]), 13)
        self.assertEqual(report["fixed_source_run_palindrome_obstruction"]["first_missing_width"], 22)

    def test_changed_literal_preserving_topology_is_rejected(self):
        row = deepcopy(self.source)
        index = next(i for i in row["initial_states"] if row["states"][i]["state"][0] == 0)
        loop = next(e for e in row["states"][index]["edges"] if e[0] == index)
        loop[2] -= 1
        with self.assertRaises(AssertionError):
            certify(row)

    def test_removed_center_is_rejected(self):
        row = deepcopy(self.source)
        edge = next(e for state in row["states"] if state["useful"] for e in state["edges"] if e[3])
        edge[3] = False
        with self.assertRaises(AssertionError):
            certify(row)

    def test_duplicate_path_is_rejected(self):
        row = deepcopy(self.source)
        index = next(i for i in row["initial_states"] if row["states"][i]["state"][0] == 0)
        loop = next(e for e in row["states"][index]["edges"] if e[0] == index)
        row["states"][index]["edges"].append(list(loop))
        with self.assertRaises(AssertionError):
            certify(row)


if __name__ == "__main__":
    unittest.main()
