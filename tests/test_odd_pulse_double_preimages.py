"""Unbounded modes, exact double predecessors, barriers, and transient lifts."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import sys
import unittest

from lychrelf.auxiliary_stationary_rays import positive_odd_base
from lychrelf.critical_odd_growth import LanguageDAG
from lychrelf.odd_depth_transfer_invariants import build_chain
from lychrelf.odd_pulse_double_preimages import control, symbolic_certificate
from lychrelf.odd_repeated_preimage_strips import language_root
from scripts.validate_odd_pulse_double_preimages import (
    check_control, check_dead_witness, raw_edges, verify, verify_symbolic,
)

ROOT = Path(__file__).resolve().parents[1]
sys.setrecursionlimit(20000)


def serialized(value):
    return json.loads(json.dumps(value))


def certificate():
    return json.loads(gzip.decompress((ROOT/'results/odd_pulse_double_preimages_certificate.json.gz').read_bytes()))


class OddPulseDoublePreimagesTests(unittest.TestCase):
    def test_unbounded_cases_with_opposite_elimination_orders(self):
        symbolic = serialized(symbolic_certificate())
        counts = verify_symbolic(symbolic)
        self.assertEqual(sum(counts.values()), 118)
        self.assertEqual(len(symbolic['cases'][:96]), 96)

    def test_false_mode_and_pulse_entry_are_rejected(self):
        original = serialized(symbolic_certificate())
        for index in (0, 96):
            changed = deepcopy(original)
            changed['cases'][index]['following_height'] += 2
            with self.assertRaises(AssertionError):
                verify_symbolic(changed)

    def test_exact_raw_products_cover_both_parities_and_late_failure(self):
        for base in (65, 173, 185, 233, 1205):
            with self.subTest(base=base):
                row = serialized(control(base))
                check_control(row)
                self.assertTrue(all(item['complete_double_predecessor_states'] == 0
                                    for item in row['nonstationary_patterns']))

    def test_missing_product_state_and_wrong_barrier_are_rejected(self):
        original = serialized(control(65))
        changed = deepcopy(original)
        changed['nonstationary_patterns'][0]['product_layer_state_counts'][0] += 1
        with self.assertRaises(AssertionError):
            check_control(changed)
        changed = deepcopy(original)
        changed['complementary_root_phase'] += 1
        with self.assertRaises(AssertionError):
            check_control(changed)

    def test_modular_exclusion_is_needed_for_a_real_local_switch(self):
        # t=4, reference A(k=2)->B(k=10), H=1->-3. The local
        # switch exists but lands at the forbidden 8*w=-15 coordinate.
        self.assertIn((8, (0, 0, 1, 0, 16)), raw_edges(17, (0, 0, 1, 0, 5), 5))
        self.assertEqual((8*(10-17)+15) % 41, 0)
        self.assertFalse(positive_odd_base(17))
        raw_edges.cache_clear()

    def test_dead_reached_prefix_is_kept_and_replayed(self):
        witness = certificate()['dead_reached_prefix_witness']
        check_dead_witness(witness)
        changed = deepcopy(witness)
        changed['outer_complete_path_asserted'] = True
        with self.assertRaises(AssertionError):
            check_dead_witness(changed)

    def test_inverse_language_stabilization_is_exact(self):
        for base in (9, 65, 173):
            graphs = build_chain(base, 4, False)
            dag = LanguageDAG(base)
            second = language_root(graphs[2], dag)
            self.assertEqual(language_root(graphs[3], dag), second)
            self.assertEqual(language_root(graphs[4], dag), second)
            for method in ('union', 'difference', 'count', 'preimage', 'finite_preimage'):
                getattr(LanguageDAG, method).cache_clear()

    def test_prefix_theorem_does_not_assert_finite_center_termination(self):
        original = certificate()
        for key in ('all_width_finite_center_termination_asserted',
                    'ordinary_lychrel_existence_asserted',
                    'all_reached_third_prefixes_have_zero_quotient'):
            changed = dict(original)
            changed[key] = True
            with self.assertRaises(AssertionError):
                verify(changed, bindings=False)


if __name__ == '__main__':
    unittest.main()
