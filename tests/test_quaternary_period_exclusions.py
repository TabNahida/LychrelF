"""All-width graph completeness, middle boundaries, and proof corruption."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.quaternary_auxiliary_defects import (
    accepts, decode, q_step, radial, realize,
)
from lychrelf.quaternary_period_exclusions import (
    accepts_graph, pack_state, period_graph, unpack_state,
)
from scripts.validate_quaternary_period_exclusions import verify_period

ROOT = Path(__file__).resolve().parents[1]


class QuaternaryPeriodExclusionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = ROOT/'results/quaternary_period_exclusions_certificate.json.gz'
        cls.data = json.loads(gzip.decompress(path.read_bytes()))
        cls.records = cls.data['periods']

    def test_complete_independent_graphs(self):
        for row, states, edges in zip(self.records, (2866, 54836), (3586, 65850)):
            verify_period(row)
            self.assertEqual(row['state_count'], states)
            self.assertEqual(row['transition_count'], edges)
            self.assertEqual(row['complement_accepting_center_labels'], 0)

    def test_middle_closures_against_literal_addition(self):
        checked = 0
        for width in range(9):
            for code in range(7**(width//2)*4**(width % 2)):
                pairs, center = decode(code, width)
                source = realize(pairs, center)
                for record in self.records:
                    current = source
                    for _ in range(2*record['period']):
                        current = q_step(*current)
                        if current is None:
                            break
                    expected = (current is not None
                                and radial(*current) == ((2,)*record['period']+pairs, center))
                    self.assertEqual(bool(accepts_graph(record, pairs, center)), expected)
                    self.assertEqual(expected, accepts(pairs, center))
                checked += 1
        self.assertEqual(checked, 4401)

    def test_missing_and_extra_edges_are_rejected(self):
        original = self.records[0]
        source = next(i for i, row in enumerate(original['transitions']) if row)
        changed = copy.deepcopy(original)
        changed['transitions'][source].pop()
        with self.assertRaises(AssertionError):
            verify_period(changed)
        changed = copy.deepcopy(original)
        changed['transitions'][source].append([0, 0])
        with self.assertRaises(AssertionError):
            verify_period(changed)

    def test_missing_root_and_false_middle_acceptance_rejected(self):
        changed = copy.deepcopy(self.records[0])
        changed['roots'].pop()
        with self.assertRaises(AssertionError):
            verify_period(changed)
        changed = copy.deepcopy(self.records[0])
        changed['terminal_masks'][0] ^= 1
        with self.assertRaises(AssertionError):
            verify_period(changed)

    def test_packing_and_exact_empty_source(self):
        for record in self.records:
            for encoded in record['states']:
                self.assertEqual(pack_state(unpack_state(encoded, record['period'])), encoded)
            self.assertTrue(accepts_graph(record, (), None))
            self.assertTrue(accepts_graph(record, (), 1))
            for center in (0, 2, 3):
                self.assertFalse(accepts_graph(record, (), center))
        with self.assertRaises(ValueError):
            period_graph(0)

    def test_precise_scope_and_preservation_claim(self):
        self.assertEqual(self.data['excluded_least_normalized_periods'], [2, 3])
        self.assertEqual(self.data['preserved_non_overview_bindings'], 1248)
        self.assertFalse(self.data['all_temporal_periods_excluded'])
        self.assertFalse(self.data['every_infinite_orbit_enters_two_map_growth_language_asserted'])
        self.assertFalse(self.data['ordinary_lychrel_existence_asserted'])
        self.assertFalse(self.data['unfinished_period_four_scout']['completed'])


if __name__ == '__main__':
    unittest.main()
