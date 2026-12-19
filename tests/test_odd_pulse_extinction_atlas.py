"""Independent arithmetic controls for the exact pulse occupancy atlas."""
from itertools import product
import unittest

from lychrelf.odd_pulse_extinction_atlas import (
    TRANSITIONS, advance, classify_constant, first_excursion_words, occupancy, terminal_excursion,
)
from lychrelf.odd_pulse_scalar import scalar_targets, boundary_values
from scripts.analyze_odd_pulse_extinction_atlas import analyze, archived_tails, raw_counterexample
from scripts.validate_odd_single_critical_depth import integer_columns


class ExtinctionAtlasTests(unittest.TestCase):
    def test_all_small_scalar_transitions(self):
        for m in range(2, 33):
            for q in range(1, m):
                for state, levels in (('L', (0,)), ('U', (1,)), ('F', (0, 1))):
                    values = {q+h*m for h in levels}
                    for C in list(range(m))+list(range(2*m+1, 3*m+1)):
                        expected = scalar_targets(2*m+1, values, (C, C+m))
                        result = advance(m, q, state, C)
                        self.assertEqual(result['first_boundary'], bool(expected & boundary_values(2*m+1)))
                        if not result['first_boundary']:
                            self.assertEqual((result['residue'], result['state']), occupancy(m, expected))

    def test_raw_columns_include_all_four_boundary_types(self):
        observed = set()
        for m in (3, 7, 11):
            b = 2*m+1
            for q in range(1, m):
                for C in list(range(m))+list(range(2*m+1, 3*m+1)):
                    for a, d in product((0, 1), repeat=2):
                        raw = {(a, d, e, f, q-e+f) for e, f in product((0, 1), repeat=2)}
                        actual = {target[4]+target[2]-target[3] for row in raw for y in (C, C+m)
                                  for _, target in integer_columns(b, row, y)}
                        expected = scalar_targets(b, {q}, (C, C+m))
                        self.assertEqual(actual, expected)
                        observed |= actual & boundary_values(b)
            integer_columns.cache_clear()
        self.assertIn(-1, observed)
        self.assertIn(0, observed)
        self.assertIn(22, observed)
        self.assertIn(23, observed)

    def test_complete_short_excursions(self):
        self.assertEqual(first_excursion_words(1), [])
        self.assertEqual(first_excursion_words(2), ['ad', 'da'])
        self.assertEqual(first_excursion_words(3), ['aad', 'aca', 'dbd', 'dda'])
        for length in range(2, 8):
            self.assertEqual(len(first_excursion_words(length)), 2**(length-1))

    def test_complement_symmetry(self):
        swap_letter = dict(a='d', b='c', c='b', d='a')
        swap_state = {'L': 'U', 'U': 'L', 'F': 'F', None: None}
        for state, row in TRANSITIONS.items():
            for letter, target in row.items():
                self.assertEqual(TRANSITIONS[swap_state[state]][swap_letter[letter]], swap_state[target])
        for m in (3, 7, 31):
            for q in range(1, m):
                for C in list(range(m))+list(range(2*m+1, 3*m+1)):
                    label = classify_constant(m, q, C)
                    self.assertEqual(classify_constant(m, m-q, 3*m-C),
                                     'B' if label == 'B' else swap_letter[label])

    def test_terminal_word_rejects_early_death(self):
        with self.assertRaises(ValueError):
            terminal_excursion(['F', 'L', 'U'], ['a', 'd', 'a'])

    def test_archived_coverage_and_counterexamples(self):
        tails = archived_tails()
        records = [analyze(tail) for tail in tails]
        self.assertEqual(len(records), 45)
        self.assertEqual(sum(bool(r['three_a_d_hits']) for r in records[:26]), 3)
        self.assertEqual(sum(bool(r['three_a_d_hits']) for r in records[26:]), 4)
        self.assertEqual(max(len(r['terminal_excursion']['word']) for r in records), 5)
        for tail, record in zip(tails, records):
            if tail['name'] in ('family_k_5', 'base_1455'):
                replay = raw_counterexample(tail, record)
                self.assertTrue(replay['raw_tail_replayed'])
                self.assertEqual(replay['three_a_d_hits'], [])


if __name__ == '__main__':
    unittest.main()
