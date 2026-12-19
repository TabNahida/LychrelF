"""Decision examples, exact cycle witnesses, and corrupted-proof rejection."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.quaternary_auxiliary_defects import decode, q_step, realize
from lychrelf.quaternary_auxiliary_normalization import decide, normalize, state_bound
from scripts.validate_quaternary_auxiliary_normalization import verify_image, verify_prefix_graph, verify_small

ROOT = Path(__file__).resolve().parents[1]


class QuaternaryAuxiliaryNormalizationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = ROOT/'results/quaternary_auxiliary_normalization_certificate.json.gz'
        cls.certificate = json.loads(gzip.decompress(path.read_bytes()))

    def test_infinite_empty_ones_and_asymmetric_defect(self):
        for source in ((0, 0), (1, 1), (269, 6), (52, 5)):
            result = decide(*source)
            self.assertEqual(result['outcome'], 'infinite')
            self.assertEqual(result['cycle_period_in_two_map_blocks'], 1)
            cycle = result['nodes'][result['cycle_start']:]
            self.assertTrue(all(row['removed_pairs_after_two_maps'] == 1 for row in cycle))

    def test_finite_rejection_modes(self):
        self.assertEqual(decide(3, 1)['reason'], 'initial_domain_failure')
        self.assertEqual(decide(0, 1)['reason'], 'normalized_domain_failure')
        result = decide(0, 2)
        self.assertEqual(result['reason'], 'normalized_width_increase')
        current, successful = (0, 2), 0
        while (following := q_step(*current)) is not None:
            current, successful = following, successful+1
        self.assertEqual(successful, 3)

    def test_padding_and_long_transient(self):
        source = realize(*decode(18759657, 17))
        result = decide(*source)
        self.assertEqual(result['outcome'], 'infinite')
        self.assertGreater(len(result['nodes']), 3)
        widths = [row['width'] for row in result['nodes']]
        self.assertEqual(widths, sorted(widths, reverse=True))
        padded = (4**(source[1]+1)+4*source[0]+1, source[1]+2)
        inner, count = normalize(*padded)
        self.assertEqual(inner, source)
        self.assertEqual(count, 1)
        self.assertEqual(decide(*padded)['outcome'], result['outcome'])

    def test_graph_rank_and_edge_mutations_rejected(self):
        graph = self.certificate['prefix_graph']
        verify_prefix_graph(graph)
        changed = copy.deepcopy(graph)
        changed['dead_ranks'][0][1] += 1
        with self.assertRaises(AssertionError):
            verify_prefix_graph(changed)
        changed = copy.deepcopy(graph)
        changed['outgoing'][0].append(0)
        with self.assertRaises(AssertionError):
            verify_prefix_graph(changed)

    def test_image_and_small_center_mutations_rejected(self):
        image = copy.deepcopy(self.certificate['image_prefix'])
        image['repeat_layer'] = 2
        with self.assertRaises(AssertionError):
            verify_image(image)
        image = copy.deepcopy(self.certificate['image_prefix'])
        image['layers'][0]['central_one_closures'] = [[[0, 0, 0, 0, 0], 0]]
        with self.assertRaises(AssertionError):
            verify_image(image)
        small = copy.deepcopy(self.certificate['small_centers'])
        small[0]['normalized_width'] = 1
        with self.assertRaises(AssertionError):
            verify_small(small)

    def test_state_bound_and_validation(self):
        self.assertEqual([state_bound(n) for n in range(4)], [1, 5, 12, 40])
        with self.assertRaises(ValueError):
            state_bound(-1)
        with self.assertRaises(ValueError):
            decide(4, 1)


if __name__ == '__main__':
    unittest.main()
