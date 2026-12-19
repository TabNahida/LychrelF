"""Complete inverse replay, finite arithmetic, and malformed evidence controls."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.plateau_backward_languages import ambiguity_pair, encode, realize
from scripts.validate_plateau_backward_languages import boundary_check, equivalent, validate

ROOT = Path(__file__).resolve().parents[1]


class PlateauBackwardLanguagesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress((ROOT/'results/plateau_backward_languages_certificate.json.gz').read_bytes()))

    def test_full_independent_validation(self):
        result = validate(self.data)
        self.assertEqual(result['stage_equivalence_checks'], 36)
        self.assertEqual(result['boundary_pairs'], 40)

    def test_wrong_acceptance_rejected(self):
        item = self.data['bases'][0]
        wrong = copy.deepcopy(item['stages'][0]['automaton'])
        wrong['accepting'] = []
        with self.assertRaises(AssertionError):
            equivalent(item['six_state_detector'], wrong, 3, 'Z', 1)

    def test_missing_odd_center_rejected(self):
        item = self.data['bases'][0]
        wrong = copy.deepcopy(item['six_state_detector'])
        wrong['rows'][wrong['start']][7] = -1
        with self.assertRaises(AssertionError):
            equivalent(item['exit_language'], wrong, 3, 'F', 0)

    def test_forged_family_outcome_rejected(self):
        row = copy.deepcopy(self.data['boundary_controls'][0])
        row['exits_after_one'] = [True, True]
        with self.assertRaises(AssertionError):
            boundary_check(row)

    def test_encoding_quotient_and_input_contract(self):
        for base in (3, 4, 10):
            for width in range(5):
                for value in range(base**width):
                    word = encode(value, width, base)
                    self.assertEqual(encode(*realize(word, base), base), word)
        for base, depth in ((2, 0), (3, -1), (True, 0)):
            with self.assertRaises(ValueError):
                ambiguity_pair(base, depth)


if __name__ == '__main__':
    unittest.main()
