"""Exact inverse languages, finite centers, and all-gap guard implications."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.binary_backward_padding import direct_wait_recovery, preimage, unsafe_output_dfa
from lychrelf.binary_output_language import accepts
from scripts.validate_binary_backward_padding import validate, verify_inverse_stage, verify_intersection

ROOT = Path(__file__).resolve().parents[1]


def direct_phase(value, width, operation, alpha):
    digits = [(value >> i) & 1 for i in range(width)]
    out, carry = [], alpha
    for a, b in zip(digits, reversed(digits)):
        out.append((a + b + carry) % 2)
        carry = (a + b + carry) // 2
    if operation in ('L', 'R') and not carry or operation in ('P', 'Z') and carry:
        return None
    if operation == 'F':
        out.append(carry)
    elif operation in ('P', 'R'):
        out.append(int(operation == 'P'))
    return sum(bit << i for i, bit in enumerate(out)), len(out)


class BackwardPaddingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = json.loads(gzip.decompress((ROOT / 'results/binary_backward_padding_certificate.json.gz').read_bytes()))

    def test_complete_independent_proof(self):
        result = validate(self.certificate)
        self.assertTrue(result['arbitrary_finite_wait_padding_after_I_proved'])
        self.assertEqual(result['preserved_non_overview_bindings'], 901)

    def test_unsafe_language_includes_short_zero_words(self):
        dfa = unsafe_output_dfa()
        for width in range(10):
            for value in range(1 << width):
                guarded = width >= 6 and value % 8 == 0 and value < 1 << (width - 3)
                self.assertEqual(accepts(dfa, value, width), not guarded)

    def test_all_single_phase_preimages_match_independent_columns(self):
        target = unsafe_output_dfa()
        for operation in ('F', 'L', 'Z', 'P', 'R'):
            for alpha in (0, 1):
                source, _ = preimage(target, operation, alpha)
                for width in range(8):
                    for value in range(1 << width):
                        result = direct_phase(value, width, operation, alpha)
                        expected = result is not None and accepts(target, *result)
                        self.assertEqual(accepts(source, value, width), expected)

    def test_wrong_preimage_language_is_rejected(self):
        target = self.certificate['unsafe_output_automaton']
        stage = copy.deepcopy(self.certificate['backward_stages'][0])
        stage['automaton']['accepting'] = []
        with self.assertRaises(AssertionError):
            verify_inverse_stage(target, stage)

    def test_empty_language_cannot_be_replaced_by_a_success(self):
        stage = copy.deepcopy(self.certificate['backward_stages'][-1])
        stage['automaton']['accepting'] = [0]
        with self.assertRaises(AssertionError):
            verify_inverse_stage(self.certificate['backward_stages'][-2]['automaton'], stage)

    def test_deleted_intersection_edge_is_rejected(self):
        frozen = json.loads(gzip.decompress((ROOT / 'results/binary_output_language_certificate.json.gz').read_bytes()))
        image = frozen['stages'][-1]['automaton']
        product = copy.deepcopy(self.certificate['short_gap_intersections_with_I'][0]['product'])
        row = next(row for row in product['successors'] if any(x >= 0 for x in row))
        row[next(i for i, x in enumerate(row) if x >= 0)] = -1
        with self.assertRaises(AssertionError):
            verify_intersection(product, self.certificate['backward_stages'][3]['automaton'], image)

    def test_two_wait_counterexample_and_three_wait_positive_control(self):
        self.assertEqual(direct_wait_recovery(173, 8, 2)['output'], [540, 12])
        self.assertEqual(direct_wait_recovery(73, 7, 3)['output'], [0, 12])
        self.assertFalse(self.certificate['backward_stages'][-1]['automaton']['accepting'])


if __name__ == '__main__':
    unittest.main()
