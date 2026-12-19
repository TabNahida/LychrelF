"""Independent graph completeness, central boundaries, and tamper detection."""
import gzip
import json
from pathlib import Path
import unittest

from scripts.validate_quaternary_period_four import (
    check_node, key, literal_controls, verify_period_four,
)

ROOT = Path(__file__).resolve().parents[1]


class QuaternaryPeriodFourTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress((ROOT/'results/quaternary_period_four_certificate.json.gz').read_bytes()))
        cls.graph = cls.data['graph']
        cls.index = {key(state): number for number, state in enumerate(cls.graph['states'])}

    def test_all_width_independent_completeness(self):
        result = verify_period_four(self.graph)
        self.assertEqual(result['all_reachable_product_states'], 1094574)
        self.assertEqual(result['reconstructed_transitions'], 1271500)
        self.assertEqual(result['accepting_center_labels'], 78)
        self.assertEqual(result['complement_accepting_center_labels'], 0)

    def test_direct_literal_center_and_short_word_controls(self):
        result = literal_controls(self.graph, maximum_width=8)
        self.assertEqual(result['all_radial_sources'], 4401)
        for center, expected in enumerate((True, False, True, False, False)):
            recognized = any(self.graph['terminal_masks'][number] & (1 << center)
                             for number in self.graph['roots'])
            self.assertEqual(bool(recognized), expected)

    def test_missing_and_extra_edges_rejected(self):
        source = next(number for number, edges in enumerate(self.graph['transitions']) if edges)
        for extra in (False, True):
            changed = dict(self.graph)
            changed['transitions'] = list(self.graph['transitions'])
            edges = list(changed['transitions'][source])
            if extra:
                edges.append([0, 0])
            else:
                edges.pop()
            changed['transitions'][source] = edges
            with self.assertRaises(AssertionError):
                check_node(changed, source, self.index)

    def test_false_center_closure_rejected(self):
        changed = dict(self.graph)
        changed['terminal_masks'] = list(self.graph['terminal_masks'])
        changed['terminal_masks'][0] ^= 1
        with self.assertRaises(AssertionError):
            check_node(changed, 0, self.index)

    def test_missing_root_and_invalid_packing_rejected(self):
        changed = dict(self.graph)
        changed['roots'] = self.graph['roots'][:-1]
        with self.assertRaises(AssertionError):
            verify_period_four(changed)
        for invalid in ((1 << 48, 0, 0), (0, 2401, 0), (0, 0, 41), (-1, 0, 0)):
            with self.assertRaises(AssertionError):
                key(invalid)

    def test_scope_is_period_four_and_auxiliary_only(self):
        self.assertEqual(self.data['excluded_least_normalized_periods_with_predecessor'], [2, 3, 4])
        self.assertEqual(self.data['preserved_non_overview_bindings'], 1277)
        self.assertTrue(self.data['all_width_period_four_exclusion_proved'])
        self.assertFalse(self.data['state_or_width_cap_used'])
        self.assertFalse(self.data['all_temporal_periods_excluded'])
        self.assertFalse(self.data['every_infinite_orbit_enters_two_map_growth_language_asserted'])
        self.assertFalse(self.data['ordinary_lychrel_existence_asserted'])


if __name__ == '__main__':
    unittest.main()
