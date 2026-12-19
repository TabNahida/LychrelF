"""Actual center closure, full basin reconstruction, and theorem scope."""
from copy import deepcopy
from itertools import product
import gzip
import json
from pathlib import Path
import sys
import unittest

from lychrelf.auxiliary_stationary_rays import q_step, radial_prefix, root_cycle
from lychrelf.critical_odd_growth import LanguageDAG
from lychrelf.odd_finite_entry import (
    center_embedding, clear_language_caches, control, depth_bound,
    local_control, symbolic_embedding, odd_basin_parity_witness,
)
from scripts.validate_odd_finite_entry import (
    CenterAudit, clear_audit_caches, verify, verify_control, verify_local,
    verify_symbolic, verify_parity_witness,
)

ROOT = Path(__file__).resolve().parents[1]
sys.setrecursionlimit(30000)


def serialized(value):
    return json.loads(json.dumps(value))


def radial_value(base, width, word):
    value = word[-1]*base**(width//2) if width % 2 else 0
    for i, symbol in enumerate(word[:width//2]):
        low = min(base-1, symbol)
        value += low*base**i+(symbol-low)*base**(width-1-i)
    return value


class OddFiniteEntryTests(unittest.TestCase):
    def test_symbolic_center_reflection_has_all_carry_cases(self):
        data = symbolic_embedding()
        verify_symbolic(data)
        self.assertEqual(len(data['carry_cases']), 16)
        broken = deepcopy(data)
        broken['carry_cases'][4]['target_flags'][1] ^= 1
        with self.assertRaises(AssertionError):
            verify_symbolic(broken)

    def test_local_center_controls_are_exact_in_both_base_parities(self):
        for base in range(2, 14):
            row = local_control(base)
            self.assertGreater(verify_local(row), 0)
        self.assertIsNone(center_embedding(9, (1, 0, 1, 0, 0), 8))

    def test_complete_basins_and_exact_short_boundaries(self):
        for base in (9, 65, 173, 185, 233):
            row = serialized(control(base))
            verify_control(row)
            self.assertEqual(row['language_word_counts'][4], 0)
            self.assertEqual(row['language_roots'][2], row['language_roots'][3])

    def test_corrupted_language_boundary_and_threshold_are_rejected(self):
        original = serialized(control(65))
        for change in ('language', 'boundary', 'threshold'):
            row = deepcopy(original)
            if change == 'language':
                row['nodes'][-1][0][0] += 1
            elif change == 'boundary':
                row['language_roots'][4] = row['language_roots'][0]
            else:
                row['minimum_initial_width_for_positive_depth'] -= 1
            with self.assertRaises(AssertionError):
                verify_control(row)
            clear_audit_caches()

    def test_finite_pullbacks_match_literal_arithmetic(self):
        # Exercise the new checker independently of the uniformly empty H
        # boundaries, including even sources and nonempty odd closures.
        for base in (3, 5):
            for width in range(6):
                source_alphabets = [range(2*base-1)]*(width//2)
                if width % 2:
                    source_alphabets += [range(base)]
                samples = []
                selected_outputs = set()
                for word in product(*source_alphabets):
                    following = q_step(radial_value(base, width, word), width, base)
                    if following is None:
                        samples.append((word, None))
                        continue
                    value, following_width = following
                    output = radial_prefix(value, following_width, base, following_width//2)
                    if following_width % 2:
                        output.append(value//base**(following_width//2) % base)
                    output = tuple(output)
                    samples.append((word, output))
                    if sum(output) % 3 != 1:
                        selected_outputs.add(output)
                producer, checker = LanguageDAG(base), CenterAudit(base)
                target, check_target = 0, 0
                for word in sorted(selected_outputs):
                    target = producer.union(target, producer.singleton(word))
                    check_target = checker.join(check_target, checker.singleton(word))
                computed = producer.finite_preimage(target, width)
                audited = checker.pullback(check_target, width)
                expected = {word for word, output in samples if output in selected_outputs}
                self.assertEqual(producer.count(computed), len(expected))
                self.assertEqual(checker.cardinality(audited), len(expected))
                for word, _ in samples:
                    self.assertEqual(producer.contains(computed, word), word in expected)
                    self.assertEqual(checker.accepts(audited, word), word in expected)
                clear_language_caches()
                clear_audit_caches()

    def test_depth_bound_threshold_and_induction_recurrence(self):
        for base in (9, 65, 173):
            length = len(root_cycle(base))
            threshold, decrease = 2*length, 2*length-2
            self.assertEqual(depth_bound(base, threshold-1), 0)
            self.assertEqual(depth_bound(base, threshold), 1)
            for width in range(threshold, threshold+5*decrease):
                self.assertEqual(depth_bound(base, width), 1+depth_bound(base, width-decrease))
        for base, width in ((5, 10), (51, 100), (17, 10), (True, 10), (9, -1), (9, True)):
            with self.assertRaises(ValueError):
                depth_bound(base, width)

    def test_full_first_predecessor_parity_is_even(self):
        for base in (9, 65, 185):
            walk = root_cycle(base)
            self.assertEqual(sum(row['input_symbol'] for row in walk) % 2, 0)
            self.assertEqual((base//2) % 2, 0)
        for base in (3, 5, 9):
            for width in range(3):
                for value in range(base**width):
                    following = q_step(value, width, base)
                    if following is not None:
                        self.assertEqual(following[0] % 2, 1)

    def test_second_predecessor_language_is_not_assumed_even(self):
        witness = serialized(odd_basin_parity_witness())
        verify_parity_witness(witness)
        witness['actual_finite_center_asserted'] = True
        with self.assertRaises(AssertionError):
            verify_parity_witness(witness)

    def test_scope_cannot_be_promoted_to_termination(self):
        path = ROOT/'results/odd_finite_entry_certificate.json.gz'
        if not path.exists():
            self.skipTest('generate the new certificate before its scope mutation test')
        data = json.loads(gzip.decompress(path.read_bytes()))
        for key in ('arbitrary_Q_termination_asserted', 'ordinary_lychrel_existence_asserted',
                    'necessary_prefix_paths_asserted_realizable'):
            broken = dict(data)
            broken[key] = True
            with self.assertRaises(AssertionError):
                verify(broken, bindings=False)


if __name__ == '__main__':
    unittest.main()
