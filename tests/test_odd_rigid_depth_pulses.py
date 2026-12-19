"""Unbounded pulse cases, exact projections, and rejected scope/lift mutations."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import sys
import unittest

from lychrelf.odd_rigid_depth_pulses import control, quotient_defect_witness
from lychrelf.odd_rigid_depth_symbolic import symbolic_certificate
from lychrelf.odd_depth_transfer_invariants import live_layers
from lychrelf.odd_live_preimage_strips import aligned_second_predecessor_graph
from lychrelf.auxiliary_stationary_rays import root_cycle
from scripts.validate_odd_rigid_depth_pulses import check_symbolic, check_base, check_defect, verify

ROOT = Path(__file__).resolve().parents[1]


def serialized(value): return json.loads(json.dumps(value))

def certificate():
    return json.loads(gzip.decompress((ROOT/'results/odd_rigid_depth_pulses_certificate.json.gz').read_bytes()))


class OddRigidDepthPulsesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))

    def test_unbounded_mode_and_construction_obligations(self):
        self.assertEqual(check_symbolic(serialized(symbolic_certificate())), 126)

    def test_exact_intermediate_languages_and_constructed_paths(self):
        for base, expected in ((9, 1), (65, 4), (233, 2), (1205, 4)):
            row = serialized(control(base))
            self.assertEqual(row['projected_words'], expected)
            check_base(row)

    def test_nonpulse_prefixes_exist_but_cannot_complete(self):
        base = 65
        graph = aligned_second_predecessor_graph(base)
        live = live_layers(graph)
        walk = root_cycle(base)
        dead_nonpulse = 0
        for phase, layer in enumerate(graph['layers']):
            ref = walk[phase % len(walk)]
            for index, state in enumerate(layer):
                if state[0] and ref['second_sum'] != base-1:
                    self.assertNotIn(index, live[phase])
                    dead_nonpulse += 1
        self.assertGreater(dead_nonpulse, 0)

    def test_actual_odd_height_prefix_violates_exact_lift(self):
        witness = serialized(quotient_defect_witness())
        check_defect(witness)
        self.assertEqual(witness['actual_normalized_carry']-witness['naive_exact_normalized_carry'], 1206)
        self.assertFalse(witness['outer_complete_path_asserted'])

    def test_missing_pulse_choice_and_changed_symbol_are_rejected(self):
        original = serialized(control(65))
        changed = deepcopy(original)
        changed['pulse_patterns'].pop()
        with self.assertRaises((AssertionError, IndexError)):
            check_base(changed)
        changed = deepcopy(original)
        changed['pulse_patterns'][1]['intermediate_word'][0] += 1
        with self.assertRaises(AssertionError):
            check_base(changed)

    def test_mutated_affine_case_or_count_is_rejected(self):
        original = serialized(symbolic_certificate())
        changed = deepcopy(original)
        changed['mode_cases'][0]['target_mode'] = 'invented'
        with self.assertRaises(AssertionError): check_symbolic(changed)
        changed = deepcopy(original)
        changed['excluded_unbounded_systems'] -= 1
        with self.assertRaises(AssertionError): check_symbolic(changed)

    def test_false_quotient_and_complete_center_claims_are_rejected(self):
        original = serialized(quotient_defect_witness())
        for field, bad in (('lift_quotient', 0), ('outer_complete_path_asserted', True),
                           ('finite_center_realizability_asserted', True)):
            changed = deepcopy(original);changed[field] = bad
            with self.assertRaises(AssertionError): check_defect(changed, reconstruct=False)

    def test_unproved_uniform_rank_claim_is_rejected(self):
        data = certificate()
        data['uniform_third_avoidance_emptiness_asserted'] = True
        with self.assertRaises(AssertionError): verify(data, bindings=False)


if __name__ == '__main__': unittest.main()
