"""Exact-language, dyadic-lift, unbounded rigidity, and scope regressions."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.auxiliary_stationary_rays import root_cycle
from lychrelf.critical_odd_growth import LanguageDAG
from lychrelf.odd_repeated_preimage_strips import language_root
from lychrelf.odd_depth_transfer_invariants import (
    build_chain, first_bad_naive_lift, height_bounds, phase_bound,
)
from scripts.validate_odd_depth_transfer_invariants import (
    bound_table, symbolic_lift_identity, verify_even_half_rigidity,
    verify_base, verify_naive_witness, verify_scope,
)

ROOT = Path(__file__).resolve().parents[1]


def serialized(value):
    return json.loads(json.dumps(value))


def certificate():
    path = ROOT/'results/odd_depth_transfer_invariants_certificate.json.gz'
    return json.loads(gzip.decompress(path.read_bytes()))


class OddDepthTransferInvariantsTests(unittest.TestCase):
    def test_closed_bounds_match_independent_cumulative_construction(self):
        for base in (5, 9, 51, 65, 767):
            table = bound_table(base, 9, 30)
            for depth, row in table.items():
                for phase, expected in enumerate(row):
                    self.assertEqual(height_bounds(base, depth, phase), expected)
        for base in (5, 65, 767):
            phase = 10**50
            for depth in range(4, 11):
                h, k = height_bounds(base, depth, phase)
                previous_h, previous_k = height_bounds(base, depth, phase-1)
                lower_h, lower_k = height_bounds(base, depth-1, phase)
                self.assertEqual(h-previous_h, lower_h+3*2**(depth-2))
                self.assertEqual(k-previous_k, lower_k+7*2**(depth-3))

    def test_symbolic_lift_and_unbounded_first_carry_rigidity(self):
        result = symbolic_lift_identity()
        self.assertEqual(result['carry_coefficient_cases'], 512)
        self.assertEqual(result['full_symbolic_lift_identities'], 1024)
        self.assertEqual(verify_even_half_rigidity(), 320)

    def test_exact_languages_at_deeper_and_exceptional_layers(self):
        for base, maximum, avoid in ((5, 4, True), (51, 7, True),
                                      (65, 3, False), (767, 4, True), (9, 3, False)):
            graphs = build_chain(base, maximum, avoid)
            dag = LanguageDAG(base)
            stationary = dag.singleton(graphs[2]['pattern'])
            language = dag.preimage(stationary)
            for depth in range(2, maximum+1):
                language = dag.preimage(dag.difference(language, stationary) if avoid else language)
                self.assertEqual(language_root(graphs[depth], dag), language)
            for name in ('union', 'difference', 'count', 'preimage', 'finite_preimage'):
                getattr(LanguageDAG, name).cache_clear()

    def test_even_half_alignment_and_zero_third_K(self):
        for base in (9, 13, 65, 129, 513):
            graphs = build_chain(base, 3)
            walk = root_cycle(base)
            for phase, layer in enumerate(graphs[2]['layers']):
                reference = walk[phase % len(walk)]['state']
                self.assertTrue(all(state[2][:2] == reference[:2] for state in layer))
            for phase, layer in enumerate(graphs[3]['layers']):
                self.assertTrue(all(state[3] == 0 for state in layer))
                self.assertLessEqual(len(layer), phase_bound(base, 3, phase))

    def test_quotient_omission_fails_on_accepted_complete_paths(self):
        for base, depth, error in ((5, 3, 6), (51, 5, 208)):
            graphs = build_chain(base, depth, True)
            witness = serialized(first_bad_naive_lift(base, graphs))
            verify_naive_witness(witness, graphs)
            self.assertEqual(witness['depth'], depth)
            self.assertEqual(witness['naive_residue_error'], error)

    def test_independent_complete_graph_reconstruction(self):
        for row in certificate()['bases']:
            if row['base'] in (5, 9, 51, 65, 767):
                verify_base(row)

    def test_missing_edge_and_false_language_count_are_rejected(self):
        original = next(row for row in certificate()['bases'] if row['base'] == 5)
        for field in ('edges', 'accepted_words', 'maximum_absolute_K', 'odd_lift_edge_occurrences'):
            row = deepcopy(original)
            row['controls'][0][field] += 1
            with self.assertRaises(AssertionError):
                verify_base(row)

    def test_mutated_coordinates_and_parity_are_rejected(self):
        graphs = build_chain(5, 3, True)
        original = serialized(first_bad_naive_lift(5, graphs))
        for field in ('correct_heights', 'naive_heights'):
            witness = deepcopy(original)
            witness[field][0] += 1
            with self.assertRaises(AssertionError):
                verify_naive_witness(witness, graphs)
        witness = deepcopy(original)
        witness['quotient_parity'] = 0
        with self.assertRaises(AssertionError):
            verify_naive_witness(witness, graphs)

    def test_false_uniform_termination_and_center_claims_are_rejected(self):
        original = certificate()
        verify_scope(original)
        for field in ('uniform_bound_on_inverse_depth_asserted', 'finite_center_realizability_asserted',
                      'ordinary_lychrel_existence_asserted'):
            changed = dict(original)
            changed[field] = True
            with self.assertRaises(AssertionError):
                verify_scope(changed)
        graphs = build_chain(5, 3, True)
        witness = serialized(first_bad_naive_lift(5, graphs))
        witness['finite_center_realizability_asserted'] = True
        with self.assertRaises(AssertionError):
            verify_naive_witness(witness, graphs)


if __name__ == '__main__':
    unittest.main()
