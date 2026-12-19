"""Complete reconstruction and mutation controls for strict branch densities."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest

from scripts.validate_base122_branch_density import (
    check_scope, recurrent_graph, validate, verify_analysis, verify_lift,
    verify_potential, verify_records,
)

ROOT = Path(__file__).resolve().parents[1]


class BranchDensityTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = ROOT/'results/base122_branch_density_certificate.json.gz'
        if path.exists():
            cls.data = json.loads(gzip.decompress(path.read_bytes()))
        else:
            from lychrelf.base122_branch_density import build
            cls.data = json.loads(json.dumps(build()))
        _, cls.words, cls.edges = recurrent_graph()
        cls.record = cls.data['records'][1]
        cls.root_lookup = {w: i for i, w in enumerate(cls.words)}
        cls.component = set(cls.record['tight_analysis']['cyclic_components'][0])
        cls.heads = {cls.words[i] for i in cls.component}
        cls.tight_edges = {tuple(e) for e in cls.record['tight_edges']
                           if e[0] in cls.component and e[1] in cls.component}

    def check_lift(self, layer):
        return verify_lift(layer, self.heads, self.tight_edges, self.root_lookup, 3)

    def test_complete_independent_reconstruction(self):
        report = validate(self.data, bindings=False)
        self.assertEqual(report['lower_narrow_density'], [43, 340])
        self.assertEqual(report['upper_narrow_density'], [47, 54])
        self.assertEqual([r['maximum_tight_run'] for r in report['records']], [84, 26])
        self.assertEqual(report['records'][0]['layers'][-1]['recurrent_vertices'], 0)

    def test_violating_potential_rejected(self):
        record = deepcopy(self.record)
        record['potential'][0] += 100
        with self.assertRaises(AssertionError):
            verify_potential(record, len(self.words), self.edges)

    def test_omitted_tight_edge_rejected(self):
        record = deepcopy(self.record)
        record['tight_edges'].pop()
        with self.assertRaises(AssertionError):
            verify_potential(record, len(self.words), self.edges)

    def test_lost_compatible_extension_rejected(self):
        layer = deepcopy(self.record['lifts'][0])
        layer['words'].pop()
        with self.assertRaises(AssertionError):
            self.check_lift(layer)

    def test_lost_discarded_raw_endpoint_rejected(self):
        layer = deepcopy(self.record['lifts'][0])
        retained = set(layer['retained_endpoint_indices'])
        index = next(i for i in range(len(layer['complete_raw_endpoints'])) if i not in retained)
        layer['complete_raw_endpoints'].pop(index)
        with self.assertRaises(AssertionError):
            self.check_lift(layer)

    def test_corrupted_terminal_carry_rejected(self):
        layer = deepcopy(self.record['lifts'][0])
        layer['complete_raw_endpoints'][0][3][0] ^= 1
        with self.assertRaises(AssertionError):
            self.check_lift(layer)

    def test_lost_retained_endpoint_rejected(self):
        layer = deepcopy(self.record['lifts'][0])
        layer['retained_endpoint_indices'].pop()
        with self.assertRaises(AssertionError):
            self.check_lift(layer)

    def test_unsupported_ancestry_filter_rejected(self):
        layer = deepcopy(self.record['lifts'][0])
        layer['ancestry_depth'] = 4
        with self.assertRaises(AssertionError):
            self.check_lift(layer)

    def test_forged_cycle_component_rejected(self):
        record = deepcopy(self.record)
        record['tight_analysis']['cyclic_components'][0].pop()
        with self.assertRaises(AssertionError):
            verify_analysis(record['tight_analysis'], len(self.words), record['tight_edges'])

    def test_changed_exit_rank_rejected(self):
        row = deepcopy(self.record['tight_analysis'])
        row['exit_ranks'][0][1] += 1
        with self.assertRaises(AssertionError):
            verify_analysis(row, len(self.words), self.record['tight_edges'])

    def test_truncated_deep_obstruction_rejected(self):
        records = deepcopy(self.data['records'])
        records[0]['lifts'].pop()
        with self.assertRaises(AssertionError):
            verify_records(records, self.words, self.edges)

    def test_forged_tight_run_bound_rejected(self):
        records = deepcopy(self.data['records'])
        records[0]['tight_analysis']['complete_tight_run_bound'] -= 1
        with self.assertRaises(AssertionError):
            verify_records(records, self.words, self.edges)

    def test_scope_and_density_mutations_rejected(self):
        changes = {'minimum_initial_width': 7, 'window_start_time': 24,
                   'minimum_width_for_spatial_argument': 10,
                   'requires_rank_zero': False, 'requires_exact_image_language_L': False,
                   'requires_window_start_in_A3': False,
                   'requires_all_window_vertices_in_recurrent_region': False,
                   'lower_narrow_density': [1, 8], 'upper_narrow_density': [7, 8]}
        for key, value in changes.items():
            with self.subTest(key=key), self.assertRaises(AssertionError):
                check_scope(dict(self.data, **{key: value}))

    def test_overclaims_rejected(self):
        for key in ('bounds_claimed_sharp', 'finite_center_acceptance_inferred',
                    'all_width_termination_asserted', 'ordinary_lychrel_existence_asserted'):
            with self.subTest(key=key), self.assertRaises(AssertionError):
                check_scope(dict(self.data, **{key: True}))


if __name__ == '__main__':
    unittest.main()
