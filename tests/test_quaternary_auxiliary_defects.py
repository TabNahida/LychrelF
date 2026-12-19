"""Boundary, literal-orbit, and independent-certificate controls."""
import copy
import gzip
import json
from pathlib import Path
import unittest

from lychrelf.quaternary_auxiliary_defects import (
    accepts, defect_seed, growth_dfa, q_step, radial, realize, word,
)
from scripts.validate_quaternary_auxiliary_defects import verify_graph

ROOT = Path(__file__).resolve().parents[1]


class QuaternaryAuxiliaryDefectsTests(unittest.TestCase):
    def test_empty_and_odd_closures(self):
        self.assertTrue(accepts(()))
        self.assertEqual([d for d in range(4) if accepts((), d)], [1])
        self.assertTrue(accepts((1, 4, 0)))
        self.assertFalse(accepts((1, 4)))
        self.assertEqual(q_step(0, 0), (1, 1))
        self.assertIsNone(q_step(3, 1))

    def test_split_independence_and_padding(self):
        for m in range(8):
            seed = defect_seed(m)
            first = q_step(*seed)
            pairs, center = radial(*seed)
            self.assertEqual(q_step(*realize(pairs, center)), first)
            second = q_step(*first)
            self.assertEqual(radial(*second), ((2,)+pairs, center))
            padded = (4**(seed[1]+1)+4*seed[0]+1, seed[1]+2)
            self.assertEqual(word(*q_step(*padded)), '1'+word(*first)+'1')

    def test_exact_nonpalindromic_family(self):
        for m in (0, 1, 2, 7, 20):
            state = defect_seed(m)
            first = '030'+('1' if m == 0 else '2'+'1'*(m-1)+'0')+'110'
            second = '0110'+'1'*m+'0302'
            for time in range(30):
                literal = word(*state)
                self.assertNotEqual(literal, literal[::-1])
                if time:
                    k, core = ((time-1)//2, first) if time % 2 else ((time-2)//2, second)
                    self.assertEqual(literal, '1'*k+core+'1'*k)
                state = q_step(*state)
                self.assertIsNotNone(state)

    def test_certificate_mutation_rejected(self):
        path = ROOT/'results/quaternary_auxiliary_defects_certificate.json.gz'
        data = json.loads(gzip.decompress(path.read_bytes()))
        verify_graph(data['dfa'])
        graph = copy.deepcopy(data['dfa'])
        graph['even_acceptance'][0] = not graph['even_acceptance'][0]
        with self.assertRaises(AssertionError):
            verify_graph(graph)
        graph = copy.deepcopy(data['dfa'])
        graph['transitions'][0][0] = (graph['transitions'][0][0]+1) % 41
        with self.assertRaises(AssertionError):
            verify_graph(graph)
        graph = copy.deepcopy(data['dfa'])
        graph['odd_accepting_digits'][0] = []
        with self.assertRaises(AssertionError):
            verify_graph(graph)

    def test_graph_and_invalid_inputs(self):
        states, rows, _, _ = growth_dfa()
        self.assertEqual(len(states), 41)
        self.assertEqual(sum(map(len, rows)), 287)
        with self.assertRaises(ValueError):
            accepts((7,))
        with self.assertRaises(ValueError):
            q_step(4, 1)
        with self.assertRaises(ValueError):
            defect_seed(-1)


if __name__ == '__main__':
    unittest.main()
