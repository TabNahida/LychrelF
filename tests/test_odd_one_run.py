"""Local carry equality, independent arithmetic and corruption controls."""
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import unittest

from lychrelf.base13 import base13_word
from lychrelf.one_run_cuts import bulk_cut, cut_edges, necklaces, useful_graph
from lychrelf.one_run_periods import boundary_edges
from scripts.base197_word import base197_word
from scripts.verify_base13_one_run import integer_proof
from scripts.verify_base197_one_run import check_columns, expand, verify_series
from scripts.verify_odd_one_run_counts import proof, step

RESULTS = Path(__file__).resolve().parents[1] / "results"


def deferred(pattern, raw):
    p = len(pattern)
    buffer = iter(raw[2*p:])
    pending = {i: next(buffer) for i in range(p) if pattern[i-1]}
    return tuple((raw[i], pending[(i+1)%p]-raw[p+i] if bit else raw[p+i])
                 for i, bit in enumerate(pattern))


def original_edges(base, pattern, state):
    p = len(pattern)
    if not state:
        sources = [(0,)*p+pattern+(1,)*sum(pattern)]
    else:
        sources = []
        for high in product((0, 1), repeat=p):
            if any(not bit and state[i][1] != high[i] for i, bit in enumerate(pattern)):
                continue
            buffer = tuple(state[i-1][1]+high[i-1] for i in range(p) if pattern[i-1])
            if all(0 <= y < base for y in buffer):
                sources.append(tuple(c for c, _ in state)+high+buffer)
    return {(deferred(pattern, e["target_state"]), e["low_digits"], e["high_digits"])
            for s in sources for e in boundary_edges(base, pattern, s, first_layer=not state)}


class CutTests(unittest.TestCase):
    def test_deferred_matches_original_including_neutral_endpoints(self):
        for b, pattern in [(3, (0, 1)), (4, (1, 1)), (3, (0, 0, 1)), (4, (1, 0, 1))]:
            ranges = [list(product((0, 1), range(-1, b) if bit else (0, 1))) for bit in pattern]
            for state in [(), *product(*ranges)]:
                self.assertEqual(set(cut_edges(b, pattern, state)),
                                 original_edges(b, pattern, state), (b, pattern, state))

    def test_quaternary_positive_control(self):
        hits = []
        for pattern in necklaces(6, 3):
            _, _, ends = useful_graph(4, pattern, (1, 2))
            if ends:
                hits.append(pattern)
        self.assertEqual(hits, [(0, 0, 1, 0, 1, 1)])

    def test_necklaces(self):
        self.assertEqual([len(list(necklaces(p, 3))) for p in (6, 8, 10)], [4, 7, 12])
        with self.assertRaises(ValueError):
            bulk_cut(13, (1,), 8)


class FamilyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data13 = json.loads((RESULTS / "base13_one_run.json").read_text())
        cls.data197 = json.loads((RESULTS / "base197_one_run.json").read_text())

    def check_return(self, b, first, expected, period):
        for _ in range(period):
            self.assertNotEqual(first, first[::-1])
            first = step(b, first)
        self.assertEqual(first, expected)

    def test_base13(self):
        self.assertEqual(integer_proof(self.data13), [0, 1, 0, 0, 2, 1, 0, 0, 0, 0])
        for branch, width in [("AX", 55), ("AY", 98), ("CX", 118), ("CY", 75)]:
            for j, k in [(0, 0), (1, 1), (5, 83)]:
                def word(n):
                    return [int(c, 13) for c in base13_word(n, loops=j, branch=branch)]
                self.assertEqual(len(word(k)), 2*width+172*j+k)
                self.check_return(13, word(k), word(k+3), 10)
        bad = deepcopy(self.data13)
        bad["arcs"]["BC"][3][0] = "0"*16
        with self.assertRaises(ValueError):
            integer_proof(bad)

    def test_base197(self):
        graph, ends = expand(self.data197)
        self.assertEqual(len(graph), 3195)
        check_columns(graph, ends)
        self.assertEqual(verify_series(self.data197["counting_graph"]), 1062)
        seen = set()
        for length in range(4):
            for bits in product("01", repeat=length):
                code = "".join(bits)
                w = base197_word(code, grammar=self.data197)
                self.assertEqual(len(w), 378+214*code.count("0")+256*code.count("1"))
                self.assertNotIn(tuple(w), seen)
                seen.add(tuple(w))
                self.check_return(197, w, base197_word(code, 3, grammar=self.data197), 6)
        bad = deepcopy(self.data197)
        bad["arcs"]["0"][0][1][0][0] -= 1
        with self.assertRaises(ValueError):
            check_columns(*expand(bad))

    def test_bad_arguments(self):
        for n in (True, -1, 1.5):
            with self.assertRaises(ValueError):
                base13_word(n)
            with self.assertRaises(ValueError):
                base197_word(k=n)
        with self.assertRaises(ValueError):
            base13_word(branch="AA")
        with self.assertRaises(ValueError):
            base197_word("012")

    def test_count_certificate(self):
        saved = json.loads((RESULTS / "odd_one_run_counts.json").read_text())
        for row in saved:
            self.assertEqual(json.loads(json.dumps(proof(row["base"]))), row)


if __name__ == "__main__":
    unittest.main()
