"""Guard projection, component-specific path costs, and cap honesty."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.binary_guarded_returns import guarded_batch
from scripts.validate_binary_guarded_returns import validate, verify_batch, verify_bounds

ROOT = Path(__file__).resolve().parents[1]


class GuardedReturnTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = json.loads(gzip.decompress((ROOT / 'results/binary_guarded_returns_certificate.json.gz').read_bytes()))
        cls.frozen = json.loads(gzip.decompress((ROOT / 'results/binary_flexible_returns_certificate.json.gz').read_bytes()))

    def test_frozen_induced_graphs_bounds_and_sources(self):
        result = validate(self.certificate, check_arithmetic=False)
        self.assertEqual([row['all_middle_return_bound'] for row in result['batches']], [9, 57])
        self.assertEqual(result['preserved_non_overview_bindings'], 864)

    def test_missing_edge_is_rejected(self):
        batch = copy.deepcopy(self.certificate['batches'][0])
        batch['layers'][3]['edges'].pop()
        with self.assertRaises(AssertionError):
            verify_batch(batch, self.frozen['batches'][0], check_arithmetic=False)

    def test_incorrect_guarded_lift_is_rejected(self):
        batch = copy.deepcopy(self.certificate['batches'][0])
        batch['layers'][2]['states'][0][0] = 1
        with self.assertRaises(AssertionError):
            verify_batch(batch, self.frozen['batches'][0], check_arithmetic=False)

    def test_component_cost_cannot_be_understated(self):
        layers = copy.deepcopy(self.certificate['batches'][1]['layers'])
        layer = next(layer for layer in layers if any(layer['component_costs']))
        index = next(i for i, value in enumerate(layer['component_costs']) if value)
        layer['component_costs'][index] -= 1
        with self.assertRaises(AssertionError):
            verify_bounds(layers)

    def test_child_component_cannot_change_parent(self):
        layers = copy.deepcopy(self.certificate['batches'][1]['layers'])
        layer = next(layer for layer in layers if layer['child_component_parents'])
        layer['child_component_parents'][0] += 1
        with self.assertRaises(AssertionError):
            verify_bounds(layers)

    def test_reduced_candidate_budget_remains_incomplete(self):
        batch = guarded_batch(self.frozen['batches'][0], candidate_cap=3)
        self.assertEqual(batch['status'], 'candidate_cap_incomplete')
        self.assertEqual(batch['frontier'], {'width': 4, 'candidate_states': 4})
        self.assertNotIn('all_middle_return_bound', batch)


if __name__ == '__main__':
    unittest.main()
