"""Exact product, finite-orbit, and counterexample scope regressions."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.critical_odd_growth import LanguageDAG
from lychrelf.odd_repeated_preimage_strips import language_root
from lychrelf.odd_deeper_preimage_transfer import chain, event_witness, literal_three_height_counterexample
from scripts.validate_odd_deeper_preimage_transfer import verify_control, verify_prefix_witness, verify_literal

ROOT = Path(__file__).resolve().parents[1]


def serialized(value):
    return json.loads(json.dumps(value))


class OddDeeperPreimageTransferTests(unittest.TestCase):
    def test_exact_third_language_and_avoidance(self):
        for base in (5, 51, 65, 75, 767):
            graphs = chain(base, 3)
            dag = LanguageDAG(base)
            stationary = dag.singleton(graphs[2]['pattern'])
            one = dag.difference(dag.preimage(stationary), stationary)
            two = dag.difference(dag.preimage(one), stationary)
            self.assertEqual(language_root(graphs[3], dag), dag.preimage(two))
        for name in ('union', 'difference', 'count', 'preimage', 'finite_preimage'):
            getattr(LanguageDAG, name).cache_clear()

    def test_literal_three_height_failure(self):
        witness = serialized(literal_three_height_counterexample())
        verify_literal(witness)
        self.assertEqual(witness['height_failures'][0]['residue_difference'], 40)
        self.assertNotIn(40, (0, 25, 27))

    def test_prefix_counterexamples_are_complete_paths(self):
        graphs = chain(51, 4)
        for depth, event in ((3, 'three_height_failure'), (4, 'twelve_landmark_failure')):
            witness = serialized(event_witness(51, graphs, depth, event))
            verify_prefix_witness(witness)
            self.assertFalse(witness['finite_center_realizability_asserted'])

    def test_mutated_literal_digit_is_rejected(self):
        witness = serialized(literal_three_height_counterexample())
        witness['states'][1][0] += 1
        with self.assertRaises(AssertionError):
            verify_literal(witness)

    def test_false_center_claim_and_false_event_are_rejected(self):
        witness = serialized(event_witness(51, chain(51, 4), 4, 'twelve_landmark_failure'))
        changed = deepcopy(witness)
        changed['finite_center_realizability_asserted'] = True
        with self.assertRaises(AssertionError):
            verify_prefix_witness(changed)
        witness['phase'] = 0
        with self.assertRaises(AssertionError):
            verify_prefix_witness(witness)

    def test_independent_graph_reconstruction(self):
        data = json.loads(gzip.decompress((ROOT/'results/odd_deeper_preimage_transfer_certificate.json.gz').read_bytes()))
        for base in (5, 51, 65, 767):
            row = next(row for row in data['bases'] if row['base'] == base)
            verify_control(row)

    def test_missing_product_edge_is_rejected(self):
        data = json.loads(gzip.decompress((ROOT/'results/odd_deeper_preimage_transfer_certificate.json.gz').read_bytes()))
        row = deepcopy(next(row for row in data['bases'] if row['base'] == 51))
        row['controls'][0]['edges'] -= 1
        with self.assertRaises(AssertionError):
            verify_control(row)


if __name__ == '__main__':
    unittest.main()
