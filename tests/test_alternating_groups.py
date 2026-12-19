"""Controls for affine arithmetic and the uniform center obstruction."""
from copy import deepcopy
from itertools import product
import json
import unittest

from scripts import verify_alternating_groups as uniform
from scripts.verify_temporal_center import moves


def example(base):
    data = json.loads(uniform.REPORT.read_bytes())
    return next(row for row in data["rows"] if row["base"] == base)


class ArithmeticTests(unittest.TestCase):
    def test_interval_and_residue(self):
        # Every non-constant slack changes sign by k=4 in this grid.
        for u, v, x, y in product(range(-4, 5), repeat=4):
            a, z = (u, v), (u+x, v+y)
            for m in (1, 2, 4):
                r, t = x-y, u+v
                brute = any(u+k*x >= 0 and v+k*y >= 0 and (r+(t-r)*k) % m == 0 for k in range(10))
                self.assertEqual(uniform.feasible(a, z, r, t, m), brute)
        n = 10**70
        self.assertTrue(uniform.feasible((-n, n), (1-n, n-1), 0, 1, 4))
        self.assertFalse(uniform.feasible((-n, n), (1-n, n-1), 1, 2, 4))

    def test_forward_free_digit_vs_raw_choices(self):
        for b in range(3, 14):
            root = ((0, 1), (-1, 0), (b-1, 1), (-1, 0))
            modes = (3, 0, 2, 1)
            words = {root, *moves(b, modes, root)[2][b-1]}
            for word in words:
                d, terminal, options, _ = moves(b, modes, word)
                label = tuple(z for pair in word for z in pair)+(d,)
                for end in range(2*b-1):
                    slacks, residue = uniform.cap(b, label, end)
                    self.assertEqual(end == terminal, not residue % 2 and min(slacks) >= 0)
                    got = set()
                    for bits in uniform.BITS:
                        slacks, x, child = uniform.branch(b, label, end, bits)
                        if x % 4 == 0 and min(slacks) >= 0:
                            got.add(tuple(zip(child[::2], child[1::2])))
                    self.assertEqual(got, options.get(end, set()))

    def test_progressions(self):
        data = uniform.coverage()
        self.assertEqual(data["excluded_classes"], 199)
        self.assertEqual(data["excluded_odd_classes"], 127)
        for b in (3, 4, 5, 7, 11, 14, 33, 46, 110, 129, 137, 16387, 32771, 32768*10**100+19):
            self.assertTrue(uniform.covered(b))
        for b in (2, 6, 9, 10, 18, 265, 521, 256*10**50+9):
            self.assertFalse(uniform.covered(b))

    def test_larger_member_of_progression(self):
        for b in (7, 8, 11, 13, 17, 19, 25):
            row = example(b)
            self.assertEqual(uniform.verify(b, row["step"], row["template"]), row["checks"])
            big = 10**13+1
            B, E, g = uniform.family_graph(b, row["step"], row["template"], big, 4)
            self.assertEqual(B, b+big*row["step"])
            self.assertEqual(uniform.verify_graph(B, E, g)["cyclic_arcs"], len(g))

    def test_invalid_invariants(self):
        row = example(8)
        template = row["template"]
        a = deepcopy(template)
        a["arcs"] = [[x, y] for x, y in a["arcs"] if x != y]
        with self.assertRaisesRegex(ValueError, "self-loop"):
            uniform.verify(8, 4, a)
        a = deepcopy(template)
        a["arcs"].remove(next(edge for edge in a["arcs"] if edge[0] != edge[1]))
        with self.assertRaisesRegex(ValueError, "cyclic children"):
            uniform.verify(8, 4, a)
        a = deepcopy(template)
        a["labels"][0][1][0] = -1
        with self.assertRaisesRegex(ValueError, "bit depending"):
            uniform.verify(8, 4, a)
        a = deepcopy(template)
        a["labels"][0][1][8] += 1
        with self.assertRaises(ValueError):
            uniform.verify(8, 4, a)
