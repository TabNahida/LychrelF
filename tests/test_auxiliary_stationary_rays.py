"""Boundary cases and deliberate corruption controls for odd auxiliary rays."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.auxiliary_stationary_rays import (
    positive_odd_base, root_cycle, q_step, realize, radial_prefix,
)
from scripts.validate_auxiliary_stationary_rays import (
    validate, verify_decision, verify_cycle, verify_padding,
    reconstruct_graph, reconstruct_buffer, verify_partition, replay_controls,
)

ROOT = Path(__file__).resolve().parents[1]


class AuxiliaryStationaryRaysTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress(
            (ROOT/'results/auxiliary_stationary_rays_certificate.json.gz').read_bytes()))
        cls.cases = {case['base']: case for case in cls.data['finite_census']['positive_cases']}

    def test_odd_base_scope(self):
        for value in (0, 1, 2, 4, -3, 5.0, True):
            with self.assertRaises(ValueError):
                positive_odd_base(value)

    def test_negative_small_bases_and_first_positive_base(self):
        for base in (3, 7):
            self.assertFalse(positive_odd_base(base))
            with self.assertRaises(ValueError):
                root_cycle(base)
        self.assertEqual(self.cases[5]['pattern'], [3, 2, 3, 6, 5, 6, 5, 2])

    def test_sufficient_progressions_beyond_census(self):
        for base in (209, 1009, 345, 413, 663):
            self.assertTrue(positive_odd_base(base))

    def test_nonunit_family_does_not_have_a_uniform_period(self):
        self.assertEqual(self.cases[9]['pattern'], [6, 12, 10, 4])
        self.assertEqual(self.cases[19]['pattern'], [16, 23, 9])
        self.assertEqual(self.cases[49]['pattern'], [46, 53, 38, 67, 60, 24])

    def test_base_five_critical_second_sums_have_forcing_successors(self):
        cycle = self.cases[5]['root_cycle']
        indices = [i for i, row in enumerate(cycle) if row['second_sum'] == 4]
        self.assertEqual(len(indices), 2)
        pairs = {(cycle[i]['class'], cycle[(i+1) % len(cycle)]['class'],
                  cycle[(i+1) % len(cycle)]['state'][4]) for i in indices}
        self.assertEqual(pairs, {('A', 'A', 0), ('D', 'D', 4)})

    def test_empty_center_has_retained_width_one_after_q(self):
        self.assertEqual(q_step(0, 0, 5), (1, 1))
        for base in (5, 19):
            pattern = self.cases[base]['pattern']
            output, width = q_step(*realize(pattern, 0, 0, base), base)
            self.assertEqual(radial_prefix(output, width, base, len(pattern)), pattern)
            self.assertEqual(output//base**len(pattern) % base, 1)

    def test_inner_failure_is_absorbed_as_one_last_pair_defect(self):
        for base in (5, 9, 19):
            self.assertIsNone(q_step(base-1, 1, base))
            pattern = self.cases[base]['pattern']
            for mirrored in (False, True):
                output, width = q_step(*realize(pattern, base-1, 1, base, mirrored), base)
                self.assertEqual(radial_prefix(output, width, base, len(pattern)),
                                 pattern[:-1]+[pattern[-1]+1])
                self.assertEqual(output//base**len(pattern) % base**2, 3*base-3)

    def test_independent_complete_census(self):
        report = validate(self.data, controls=False)
        self.assertEqual((report['complete_graphs'], report['positive_bases']), (100, 58))
        self.assertEqual((report['fixed_states'], report['fixed_edges']), (12998, 12914))
        self.assertEqual((report['phase_states'], report['phase_edges']), (8132, 8132))

    def test_independent_two_branch_and_duration_controls(self):
        record = replay_controls(self.data['literal_controls'], list(self.cases.values()))
        self.assertEqual(record['branch_counts'], [84, 36])
        self.assertEqual(record['guaranteed_maps_replayed'], 352)

    def test_missing_stationary_edge_is_rejected(self):
        graph = copy.deepcopy(self.data['finite_census']['fixed_graphs'][1])
        graph['edges'].pop()
        with self.assertRaises(AssertionError):
            reconstruct_graph(graph)

    def test_replacing_q_root_with_p_root_is_rejected(self):
        graph = copy.deepcopy(self.data['finite_census']['fixed_graphs'][1])
        graph['states'][0] = [1, 0, 0, 0, 0]
        with self.assertRaises(AssertionError):
            reconstruct_graph(graph)

    def test_false_cyclic_membership_is_rejected(self):
        graph = copy.deepcopy(self.data['finite_census']['fixed_graphs'][1])
        graph['cyclic_vertices'] = []
        with self.assertRaises(AssertionError):
            verify_partition(graph)

    def test_wrong_trap_indices_are_rejected(self):
        row = copy.deepcopy(self.data['modular_decisions'][0])
        self.assertTrue(row['trap_indices'])
        row['trap_indices'] = []
        with self.assertRaises(AssertionError):
            verify_decision(row)

    def test_wrong_cycle_column_is_rejected(self):
        case = copy.deepcopy(self.cases[5])
        case['root_cycle'][0]['second_sum'] += 1
        with self.assertRaises(AssertionError):
            verify_cycle(case, self.data['modular_decisions'][1])

    def test_missing_incorrect_output_edge_is_rejected(self):
        graph = copy.deepcopy(self.cases[5]['buffer_graph'])
        self.assertTrue(graph['incorrect_output_edges'])
        del graph['edges'][graph['incorrect_output_edges'][0]]
        with self.assertRaises(AssertionError):
            reconstruct_buffer(graph)

    def test_padding_constants_and_domain_scope_are_checked(self):
        case = self.cases[5]
        for key, value in (('D', case['padding']['D']+1),
                           ('last_pair_sum', 3), ('inner_domain_equivalence_asserted', True),
                           ('inner_overflow_adds_one_to_last_pair', False)):
            padding = dict(case['padding'])
            padding[key] = value
            with self.assertRaises(AssertionError):
                verify_padding(5, case['pattern'], padding)

    def test_unproved_global_claims_are_rejected(self):
        for key in ('ordinary_lychrel_existence_asserted', 'source_domain_equivalence_asserted',
                    'one_fixed_finite_seed_infinite_survival_asserted', 'finite_census_used_as_all_base_proof'):
            data = dict(self.data)
            data[key] = True
            with self.assertRaises(AssertionError):
                validate(data, controls=False, hashes=False)

    def test_criterion_residue_is_not_inherited_from_p(self):
        data = dict(self.data)
        data['criterion_excluded_signed_residue'] = 1
        with self.assertRaises(AssertionError):
            validate(data, controls=False, hashes=False)


if __name__ == '__main__':
    unittest.main()
