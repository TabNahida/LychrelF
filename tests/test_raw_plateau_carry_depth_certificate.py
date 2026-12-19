"""Negative controls for the independent all-width prefix certificate."""

from copy import deepcopy
import gzip
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from validate_raw_plateau_carry_depth import audit_graph, decode_nodes


class RawPlateauCarryDepthCertificateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = json.loads(gzip.decompress((ROOT / "results/raw_plateau_carry_depth_certificates.json.gz").read_bytes()))
        cls.nodes = decode_nodes(source["nodes"])
        cls.graph = next(graph for graph in source["graphs"]
                         if graph["summary"]["base"] == 14 and graph["summary"]["raw_predecessor_depth"] == 2)

    def test_missing_transition_is_rejected(self):
        graph = deepcopy(self.graph)
        row = next(row for row in graph["edges"] if row)
        row.pop()
        graph["summary"]["edges"] -= 1
        with self.assertRaises(AssertionError):
            audit_graph(graph, self.nodes)

    def test_missing_start_state_is_rejected(self):
        graph = deepcopy(self.graph)
        graph["initial_states"].pop()
        with self.assertRaises(AssertionError):
            audit_graph(graph, self.nodes)

    def test_incorrect_depth_offset_is_rejected(self):
        graph = deepcopy(self.graph)
        graph["summary"]["first_decisive_inner_depth_bound"] -= 1
        with self.assertRaises(AssertionError):
            audit_graph(graph, self.nodes)

    def test_non_topological_interning_is_rejected(self):
        with self.assertRaises(AssertionError):
            decode_nodes([["n"], ["t", [2]], ["i", 1]])


if __name__ == "__main__":
    unittest.main()
