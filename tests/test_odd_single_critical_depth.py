"""Independent unbounded coverage and adversarial obstruction mutations."""
from copy import deepcopy
from pathlib import Path
import gzip
import json
import unittest

from lychrelf.odd_single_critical_depth import local_case, nonnegative, inverse_column, insert
from scripts.validate_odd_single_critical_depth import verify_case, verify_control, verify_data, intersect

ROOT = Path(__file__).resolve().parents[1]


class OddSingleCriticalDepthTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress((ROOT/'results/odd_single_critical_depth_certificate.json.gz').read_bytes()))

    def test_complete_independent_verification(self):
        result = verify_data(self.data)
        self.assertEqual(result['unbounded_symbolic_cases'], 32)
        self.assertEqual(result['whole_root_control_bases'], 12)
        self.assertIsNone(result['parameter_upper_bound'])

    def test_missing_residue_and_duplicate_case_are_rejected(self):
        for mutation in ('missing', 'duplicate'):
            data = deepcopy(self.data)
            if mutation == 'missing':
                data['symbolic_cases'].pop()
            else:
                data['symbolic_cases'][1] = data['symbolic_cases'][0]
            with self.assertRaises(AssertionError):
                verify_data(data)

    def test_missing_state_wrong_carry_and_bounded_domain_are_rejected(self):
        for mutation in ('state', 'carry', 'domain'):
            case = deepcopy(self.data['symbolic_cases'][0])
            if mutation == 'state':
                case['layers'][3].pop()
            elif mutation == 'carry':
                case['layers'][3][0]['stack'][0][0] ^= 1
            else:
                case['layers'][3][0]['domains'][0][1] = 10**50
            with self.assertRaises(AssertionError):
                verify_case(case, 3, 2, 2)

    def test_wrong_stationary_reference_and_early_extinction_are_rejected(self):
        for mutation in ('reference', 'empty'):
            case = deepcopy(self.data['symbolic_cases'][0])
            if mutation == 'reference':
                case['reference_normalized'][-1][-1] = 24
            else:
                case['layers'][-2] = []
                case['state_domain_counts'][-2] = 0
            with self.assertRaises(AssertionError):
                verify_case(case, 3, 2, 2)

    def test_false_temporal_scope_is_rejected(self):
        for field in ('two_critical_sites_asserted', 'other_valuations_asserted',
                      'all_trajectories_enter_S_asserted', 'ordinary_lychrel_existence_asserted'):
            data = dict(self.data)
            data[field] = True
            with self.assertRaises(AssertionError):
                verify_data(data)
        data = dict(self.data)
        data['initial_width_scope'] = 'all widths'
        with self.assertRaises(AssertionError):
            verify_data(data)

    def test_whole_root_wrong_critical_site_and_counts_are_rejected(self):
        for mutation in ('site', 'count'):
            record = deepcopy(self.data['whole_root_controls'][0])
            if mutation == 'site':
                record['critical_phase'] += 1
            else:
                record['cases'][0]['layer_counts'][-2] += 1
            with self.assertRaises(AssertionError):
                verify_control(record)

    def test_exact_interval_bounds_include_remote_witnesses(self):
        for a in range(-7, 8):
            for c in range(-9, 10):
                expected = [x for x in range(-11, 12) if a*x+c >= 0]
                left = nonnegative((-11, 11), (a, c))
                right = intersect((-11, 11), [(a, c)])
                self.assertEqual(left, right)
                self.assertEqual([] if left is None else list(range(left[0], left[1]+1)), expected)
        self.assertEqual(nonnegative((0, None), (1, -10**100)), (10**100, None))
        self.assertEqual(intersect((0, None), [(1, -10**100)]), (10**100, None))

    def test_parameter_parity_cannot_be_silently_discarded(self):
        with self.assertRaises(AssertionError):
            list(inverse_column((1, 3), (0, 0, 1, 0, (0, 0)), (1, 0), (0, None)))
        with self.assertRaises(ValueError):
            local_case(1, 3, 1)

    def test_interval_union_preserves_gaps_and_infinity(self):
        graph = {}
        for domain in ((9, None), (1, 2), (5, 7), (3, 4)):
            insert(graph, 'state', domain)
        self.assertEqual(graph['state'], [(1, 7), (9, None)])
        insert(graph, 'state', (8, 8))
        self.assertEqual(graph['state'], [(1, None)])


if __name__ == '__main__':
    unittest.main()
