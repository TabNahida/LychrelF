"""Independent carry reconstruction and actual exceptional finite dynamics."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.odd_auxiliary_growth import analyze_base, base_five_counterexample, inverse_edges
from scripts.validate_odd_auxiliary_growth import forward, validate, verify_relation, verify_counterexample

ROOT = Path(__file__).resolve().parents[1]


class OddAuxiliaryGrowthTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress((ROOT/'results/odd_auxiliary_growth.json.gz').read_bytes()))

    def test_new_base_obstructions_and_exception(self):
        for base in (9, 13, 29):
            self.assertTrue(analyze_base(base)['all_width_growth_obstruction_proved'])
        self.assertFalse(analyze_base(5)['all_width_growth_obstruction_proved'])

    def test_inverse_and_forward_column_relations_agree(self):
        row = analyze_base(5)
        states = {tuple(q) for name in ('preimage_relation', 'image_product_relation')
                  for layer in row[name]['layers'] for q, _ in layer}
        for state in states:
            expected = {(output, symbol, z) for symbol in range(9)
                        for output, z in forward(5, state, symbol)}
            actual = {(output, symbol, z) for output in range(9)
                      for symbol, z in inverse_edges(5, state, output)}
            self.assertEqual(actual, expected)

    def test_literal_backward_persistence_counterexample(self):
        record = json.loads(json.dumps(base_five_counterexample()))
        verify_counterexample(record)
        self.assertEqual(record['states'][2], [352267608053, 18])
        self.assertNotEqual(record['radial_prefixes'][1], record['stationary_pattern'])

    def test_critical_states_are_not_a_growth_proof(self):
        row = analyze_base(51)
        self.assertTrue(row['critical_arithmetic_criterion'])
        self.assertEqual(len(row['short_source_closures']), 2)
        self.assertFalse(row['all_width_growth_obstruction_proved'])

    def test_missing_layer_edge_is_rejected(self):
        row = copy.deepcopy(next(r for r in self.data['bases'] if r['base'] == 9))
        row['preimage_relation']['edges'][0].pop()
        with self.assertRaises(AssertionError):
            verify_relation(9, row['pattern'], row['T_options'], row['preimage_relation'], False)

    def test_counterexample_value_corruption_is_rejected(self):
        row = copy.deepcopy(self.data['base_five_counterexample'])
        row['states'][1][0] += 1
        with self.assertRaises(AssertionError):
            verify_counterexample(row)

    def test_all_unbounded_scope_extrapolations_are_rejected(self):
        for key in ('obstruction_for_all_noncritical_bases_asserted',
                    'all_odd_Q_orbits_terminate_asserted', 'ordinary_lychrel_existence_asserted'):
            data = dict(self.data)
            data[key] = True
            with self.assertRaises(AssertionError):
                validate(data, hashes=False)


if __name__ == '__main__':
    unittest.main()
