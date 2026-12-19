"""Corruption and boundary checks for the exact critical-head basin proof."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.base122_head_basin import build_certificate, odd_finite_image
from lychrelf.critical_odd_growth import LanguageDAG
from lychrelf.even_auxiliary_growth import q, pad, prefix
from scripts.validate_base122_head_basin import verify_mathematics


class Base122HeadBasinTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(json.dumps(build_certificate()))

    def test_complete_basin_and_boundary(self):
        row = verify_mathematics(self.data)
        self.assertEqual(row['boundary_image_count'], 11)
        self.assertEqual(row['complete_avoiding_language_counts'][-1], 0)

    def test_wrong_layer_count_rejected(self):
        data = deepcopy(self.data)
        data['avoiding_counts'][3] += 1
        with self.assertRaises(AssertionError):
            verify_mathematics(data)

    def test_false_return_flag_rejected(self):
        data = deepcopy(self.data)
        data['head_in_preimage'][2] = True
        with self.assertRaises(AssertionError):
            verify_mathematics(data)

    def test_missing_boundary_image_rejected(self):
        data = deepcopy(self.data)
        data['boundary_image_words'].pop()
        with self.assertRaises(AssertionError):
            verify_mathematics(data)

    def test_false_literal_exit_rejected(self):
        data = deepcopy(self.data)
        data['boundary_exit_traces'][0]['states'][-1][0] += 1
        with self.assertRaises(AssertionError):
            verify_mathematics(data)

    def test_false_first_entry_witness_rejected(self):
        data = deepcopy(self.data)
        data['four_map_first_entry_witness'][1][0] += 1
        with self.assertRaises(AssertionError):
            verify_mathematics(data)

    def test_unsupported_infinity_claim_rejected(self):
        data = deepcopy(self.data)
        data['infinite_finite_Q_seed_asserted'] = True
        with self.assertRaises(AssertionError):
            verify_mathematics(data)

    def test_odd_finite_image_against_literal_small_sources(self):
        for base in (2, 3, 4, 6, 26, 122):
            dag = LanguageDAG(base)
            source = dag.node((x, 1) for x in range(base))
            image = odd_finite_image(dag, source, 1)
            actual = set()
            for x in range(base):
                target = q(x, 1, base)
                if target is not None:
                    actual.add(prefix(*target, 1, base)[0])
            self.assertEqual({x for x in range(2*base-1) if dag.contains(image, (x,))}, actual)


if __name__ == '__main__':
    unittest.main()
