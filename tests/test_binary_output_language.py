"""Exact image words, finite-center membership, and a failed invariant."""
import copy
import json
import unittest

from lychrelf.binary_output_language import OutputQuery, image_words, prefix_automata, waiting_trace
from scripts.validate_binary_output_language import UNIVERSAL, verify_image_stage, verify_query


def whole_integer_image(value, width, steps):
    number = (95 << (width + 7)) + (value << 7) + 32
    exteriors = ((29, 98, 0), (64, 95, 1), (61, 97, 0), (0, 95, 1))
    for low, high, grows in exteriors[:steps]:
        number += int(bin(number)[2:][::-1], 2)
        width += grows
        if number.bit_length() != width + 14 or number % 128 != low or number >> (width + 7) != high:
            return None
    return (number >> 7) % (1 << width), width


class OutputLanguageTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.image, cls.stages = prefix_automata()

    def test_each_image_stage_matches_whole_integer_images(self):
        for step, stage in enumerate(self.stages, 1):
            data = stage['automaton']
            dfa = data['rows'], set(data['accepting']), data['start']
            growth = sum(s['operation'] in ('F', 'P') for s in self.stages[:step])
            for n in range(9):
                actual = {result[0] for x in range(1 << n)
                          if (result := whole_integer_image(x, n, step)) is not None}
                self.assertEqual(set(image_words(dfa, n + growth)), actual)

    def test_small_image_includes_the_one_bit_source(self):
        self.assertEqual(list(image_words(self.image, 3)), [5])
        self.assertEqual(whole_integer_image(1, 1, 4), (5, 3))
        self.assertTrue(OutputQuery(0).contains(5, 3))

    def test_counterexample_source_and_all_twelve_nonmembers(self):
        self.assertEqual(whole_integer_image(2068541, 21, 4), (5029793, 23))
        self.assertTrue(OutputQuery(0).contains(5029793, 23))
        value, width = 120842372, 27
        for _ in range(3):
            for gap in range(4):
                self.assertFalse(OutputQuery(gap).contains(value, width))
            value = (value - (1 << (width - 1))) // 2
            width -= 2

    def test_negative_query_needs_exact_center_rejection(self):
        query = OutputQuery(2).certificate(26866754, 25)
        self.assertEqual(len(query['levels'][-1]), 224)
        self.assertEqual(len(query['centers']), 448)
        self.assertFalse(query['accepted'])
        self.assertFalse(query['witnesses'])

    def test_cycle_is_a_proved_wait_not_a_finite_reset(self):
        trace = waiting_trace(5029793, 23)
        self.assertEqual(trace['status'], 'proved_infinite_wait')
        self.assertEqual(trace['cycle_start'], 5)
        self.assertEqual(trace['trace'][4]['middle'], [120842372, 27])
        self.assertEqual(trace['trace'][5]['normalized'][:2], (12448819, 24))
        self.assertEqual(trace['trace'][6]['normalized'][:2], (5043233, 23))
        self.assertEqual(trace['trace'][7]['normalized'][:2], (12448819, 24))

    def test_independent_validator_rejects_missing_query_transition(self):
        query = json.loads(json.dumps(OutputQuery(0).certificate(120842372, 27)))
        verify_query(query)
        broken = copy.deepcopy(query)
        next(row for row in broken['transitions'] if row).pop()
        with self.assertRaises(AssertionError):
            verify_query(broken)

    def test_independent_validator_rejects_changed_center_and_language(self):
        query = json.loads(json.dumps(OutputQuery(2).certificate(26866754, 25)))
        verify_query(query)
        query['centers'][0][2] = (0, 0)
        with self.assertRaises(AssertionError):
            verify_query(query)
        stage = json.loads(json.dumps(self.stages[0]))
        verify_image_stage(UNIVERSAL, stage)
        stage['automaton']['accepting'] = []
        with self.assertRaises(AssertionError):
            verify_image_stage(UNIVERSAL, stage)


if __name__ == '__main__':
    unittest.main()
