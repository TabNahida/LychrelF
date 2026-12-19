"""Proof-contract controls for stationary radial plateau buffers."""
from copy import deepcopy
import unittest
from lychrelf.stationary_plateau_buffers import build_certificate, seed
from scripts.validate_stationary_plateau_buffers import check_buffer, check_fixed, plateau, prefix, validate


class StationaryPlateauBuffersTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = build_certificate()

    def test_independent_complete_graphs(self):
        result = validate(self.certificate, controls=False)
        self.assertEqual(len(result['fixed_graphs']), 34)
        self.assertEqual(len(result['buffer_graphs']), 8)

    def test_missing_fixed_edge_rejected(self):
        graph = deepcopy(self.certificate['fixed_graphs'][1])
        graph['edges'].pop()
        with self.assertRaises(AssertionError):
            check_fixed(graph)

    def test_missing_bad_buffer_edge_rejected(self):
        graph = deepcopy(self.certificate['buffer_graphs'][0])
        del graph['edges'][graph['incorrect_output_edges'][0]]
        with self.assertRaises(AssertionError):
            check_buffer(graph)

    def test_wrong_output_rejected(self):
        graph = deepcopy(self.certificate['buffer_graphs'][0])
        a, z, symbol = graph['edges'][0]
        graph['edges'][0] = (a, z, symbol+1)
        with self.assertRaises(AssertionError):
            check_buffer(graph)

    def test_no_loss_claim_rejected(self):
        graph = deepcopy(self.certificate['buffer_graphs'][0])
        graph['prefix_pairs_lost_per_map'] = 0
        with self.assertRaises(AssertionError):
            check_buffer(graph)

    def test_single_seed_infinite_claim_rejected(self):
        certificate = deepcopy(self.certificate)
        certificate['one_fixed_finite_seed_infinite_survival_asserted'] = True
        with self.assertRaises(AssertionError):
            validate(certificate, controls=False)

    def test_finite_center_both_parities_and_leading_zeroes(self):
        for graph in self.certificate['buffer_graphs']:
            base, pattern = graph['base'], graph['pattern']
            for pairs in (1, len(pattern), len(pattern)+1):
                for center in ((), (0,), (base-1,), (0, base-1)):
                    word = seed(base, pattern, pairs, center)
                    value = sum(d*base**i for i, d in enumerate(word))
                    width = len(word)
                    self.assertEqual(prefix(value, width, base, pairs),
                                     [pattern[i % len(pattern)] for i in range(pairs)])
                    for _ in range(pairs):
                        result = plateau(value, width, base)
                        self.assertIsNotNone(result)
                        value, width = result

    def test_seed_input_contract(self):
        for args in ((1, [1], 1), (4, [], 1), (4, [7], 1), (4, [2, 1, 4], 0),
                     (4, [2, 1, 4], True), (4, [2, 1, 4], 1, (4,))):
            with self.assertRaises(ValueError):
                seed(*args)


if __name__ == '__main__':
    unittest.main()
