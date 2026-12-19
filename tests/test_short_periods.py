"""Checks for the short returns, inverse formulas and frontier searches."""
from collections import Counter
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from lychrelf.one_run_cuts import cut_edges, necklaces, one_run_base_bound
from scripts import certify_one_run_frontiers as front
from scripts import verify_one_run_frontiers as frontier_review
from scripts import verify_period_three as three
from scripts import verify_short_periods as short
from scripts.certify_period_three import moves
from scripts.certify_short_periods import cases
from scripts.one_run_catalog import catalogue, step
from scripts.period_three_word import period_three_word
from scripts.verify_odd_short_entries import check_entry
from scripts.verify_one_overflow_density import grid, check_residues
from scripts.verify_one_overflow_ends import verify as ends
from scripts.verify_one_run_multiplicity import STATES, matrix_proof

ROOT = Path(__file__).resolve().parents[1]


def result(name):
    return json.loads((ROOT/f"results/{name}.json").read_text())


class ShortReturnTests(unittest.TestCase):
    def test_finite_base_bound(self):
        for p in range(2, 8):
            for g in range(1, p):
                factor = 2**(p-g)
                D, R = factor-1, g*factor
                M = 1
                for w in range(1, 9):
                    M = R*M+(D+R)*D**(w-1)
                    m = 2**p-1
                    self.assertEqual(one_run_base_bound(p, g, w), m*M+(m-1)*D**w)
        self.assertEqual(one_run_base_bound(3, 1, 10), 56181149)
        for args in [(1, 1, 3), (5, 0, 4), (3, 1, 0), (4, 2, True)]:
            with self.assertRaises(ValueError):
                one_run_base_bound(*args)
        with self.assertRaises(ValueError):
            one_run_base_bound(5, 1, 1, denominator=3)

    def test_period_three_edges_against_literal_sum_enumeration(self):
        for b in (4, 5, 6, 7):
            choices = list(product((0, 1), repeat=2))
            offsets = list(product((0, 1), range(-1, b)))
            for state in [(), *product(choices, choices, offsets)]:
                actual = Counter((t, x+y) for t, x, y in cut_edges(b, (0, 0, 1), state))
                self.assertEqual(actual, Counter(moves(b, state)))

    def test_shortest_literal(self):
        self.assertEqual(ends()["terminal_layer_pairs"], 57)
        for k in (0, 1, 2, 33):
            w = tuple(period_three_word(k=k))
            self.assertEqual(len(w), 18+k)
            for _ in range(3):
                self.assertNotEqual(w, w[::-1])
                w = step(9213, w)
            self.assertEqual(list(w), period_three_word(k=k+1))
        with self.assertRaises(ValueError):
            period_three_word(10)

    def test_language_mutation_and_raw_control(self):
        data = result("period_three_languages")[1]
        hit = result("period_three_census")["accepting"][1]
        graph, end, digit, _ = three.local(data)
        self.assertEqual(three.compare_raw(hit, graph, end, digit)["equivalent_subsets"], 11)
        bad = deepcopy(data)
        bad["arcs"][2][4] += 1
        with self.assertRaises(ValueError):
            three.local(bad)
        bad = deepcopy(data)
        bad["ends"]["10"] += 1
        with self.assertRaises(ValueError):
            three.local(bad)

    def test_catalogue_interpolation(self):
        entries = catalogue()
        self.assertTrue({4, 13, 197, 2076, 2826, 3921, 9213, 1634662, 1965246} <= set(entries))
        for b, f in entries.items():
            bits = tuple(map(int, f.schedule))
            self.assertEqual(len(short.check_seed(b, bits, f.digit, list(f.seed))), len(bits))
            self.assertLessEqual(b, one_run_base_bound(len(bits), sum(bits), f.width))
            for word in f.phases(3):
                self.assertNotEqual(word, word[::-1])
            with self.assertRaises(ValueError):
                f.word(-1)
        f = entries[2076]
        with self.assertRaises(ValueError):
            short.check_seed(2076, (0, 1, 0, 1), f.digit+1, list(f.seed))

    def test_complete_short_ranges(self):
        stored = result("short_periods")
        self.assertEqual({(b, p): ds for b, p, ds in cases()}, dict(short.expected()))
        self.assertEqual(len(stored["rows"]), 8758)
        self.assertEqual(len(short.smaller_period_check()["edges"]), 2)
        stored["rows"].pop()
        # Keep only rows with zero distances to avoid witness recovery in this test.
        stored["rows"] = [r for r in stored["rows"] if not any(r[6:])]
        with self.assertRaises(ValueError):
            short.verify(stored)

    def test_short_entries(self):
        for row in result("odd_short_entries"):
            self.assertIn(check_entry(row), [(13, 101, 31), (197, 369, 26)])
            bad = deepcopy(row)
            bad["digits"][0] = 0
            with self.assertRaises(ValueError):
                check_entry(bad)
            bad = deepcopy(row)
            bad["entrance_steps"] -= 1
            with self.assertRaises(ValueError):
                check_entry(bad)

    def test_density_controls(self):
        self.assertEqual(check_residues(3, 2, 3)["residues"], 64)
        self.assertEqual(check_residues(3, 1, 3)["populations"], {0: 64})
        self.assertEqual(grid(4, 0, 2)["maxima"], [2, 4])

    def test_affine_edges_against_both_column_additions(self):
        for item in result("one_run_multiplicity")["matrices"]:
            k, j = item["residue"], item["numerator"]
            self.assertEqual(json.loads(json.dumps(matrix_proof(k, j))), item)
            for s in (0, 1, 83):
                b = 49*(k+4*s)+1
                total = 2*(4*j*(b-1)//7 % (b-1))
                allowed = {total, total+(b-1)*(1 if total < b-1 else -1)}
                for u, row in enumerate(item["rows"]):
                    used = set()
                    for v, a, d, offset, slope in row:
                        q = offset+s*slope
                        self.assertLessEqual(a+d*s, min(q+1, 2*b-1-q))
                        self.assertGreater(a+d*s, 0)
                        for i in (0, 2):
                            c, h = STATES[u][i:i+2]
                            C, H = STATES[v][i:i+2]
                            self.assertEqual((q+c)//b, C)
                            self.assertEqual((q+H)//b, h)
                            q = (q+c)%b + (q+H)%b
                        self.assertIn(q, allowed)
                        self.assertNotIn((v, q), used)
                        used.add((v, q))


class FrontierTests(unittest.TestCase):
    def test_coverage_and_failed_run(self):
        rows = list(front.cases())
        self.assertEqual({(b, p, g): ds for b, p, g, ds in rows}, dict(frontier_review.expected()))
        self.assertEqual(len(rows), 131)
        self.assertEqual([g for b, p, g, ds in rows if p == 48], [15, 18, 21])
        with self.assertRaises(ValueError):
            front.audit_output("001 1 1 10 4 3\n", 3, 1)
        with self.assertRaises(ValueError):
            front.audit_output("total 2 1 10 4 3\n", 3, 1)

    @unittest.skipUnless(shutil.which("g++"), "C++20 compiler required")
    def test_segment_tables_and_endpoint_patterns(self):
        with tempfile.TemporaryDirectory() as tmp:
            exe = Path(tmp)/"check_tables"
            subprocess.run(["g++", "-std=c++20", "-O2", "-Wno-return-type", "-fopenmp",
                            ROOT/"tests/check_one_run_tables.cpp", "-o", exe], check=True)
            self.assertEqual(subprocess.check_output([exe], text=True).strip(),
                             "16368 tables and 194800 transitions")
            front.compile_engine(front.SOURCE, exe)
            for b, p, g in [(6, 4, 2), (6, 8, 3), (10, 6, 3), (10, 8, 3)]:
                roots = sum(any(cut_edges(b, bits, ())) for bits in necklaces(p, g))
                output = subprocess.check_output([exe, str(b), str(p), str(g)], text=True)
                self.assertEqual(front.audit_output(output, p, g)["patterns"], roots)


if __name__ == "__main__":
    unittest.main()
