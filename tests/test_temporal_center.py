"""Carry convention, arbitrary-winding invariants and negative controls."""
from itertools import product
from pathlib import Path
import subprocess
import unittest

from lychrelf import paired
from scripts import verify_temporal_center as center
from scripts.native import executable


class TemporalTests(unittest.TestCase):
    def test_scc_edges_without_component_algorithm(self):
        for n in (1, 2, 3):
            for mask in range(1 << (n*n)):
                g = [[j for j in range(n) if mask >> (n*i+j) & 1] for i in range(n)]
                paths = [{i} for i in range(n)]
                for _ in range(n):
                    paths = [p.union(j for k in p for j in g[k]) for p in paths]
                self.assertEqual(set(center.cyclic_edges(g)),
                                 {(i, j) for i in range(n) for j in g[i] if i in paths[j]})

    def test_all_small_neutral_groups_and_children(self):
        for b in range(3, 8):
            for modes in ((3, 2), (3, 0, 2, 1), (3, 0, 0, 2), (3, 2, 1, 1)):
                word = "".join("OOHL"[m] for m in modes)
                initial = {paired.neutral(b, word, "".join(c))
                           for c in product("01", repeat=len(word))}
                children = set(initial)
                for a in initial:
                    for row in paired.group_info(b, word, a)[2].values():
                        children.update(row)
                for label in children:
                    q, cap, moves, ready = center.moves(b, modes, label)
                    demand, end, edges = paired.group_info(b, word, label)
                    self.assertEqual((q, cap), (demand, None if end == -1 else end))
                    self.assertEqual(moves, {x: set(y) for x, y in edges.items()})
                    self.assertEqual(ready, set(edges) | ({end} if end >= 0 else set()))

    def test_rotation_and_complement(self):
        for b, bits, carries in center.CASES:
            for odd in range(2):
                pat = paired.modes(bits, odd)
                ref = paired.center_groups(pat, paired.neutral(b, pat, carries))
                order, labels = center.groups(b, bits, carries, odd)
                expected = [(word, cut) for word, cut in ref]
                self.assertEqual(expected, [("".join("OOHL"[m] for m in order[i]), label)
                                            for i, label in labels])
                opposite = carries.translate(str.maketrans("01", "10"))
                self.assertEqual([(b**int(m == "H")-2-a, 2-b**int(m == "L")-d)
                                  for m, (a, d) in zip(pat, paired.neutral(b, pat, carries))],
                                 list(paired.neutral(b, pat, opposite)))

    def test_alternating_exterior(self):
        rows = center.seven_exterior()
        self.assertEqual(len(rows), 11)
        for b in (7, 13):
            labels, digits = center.strip_roots(b)
            self.assertEqual(len(labels), len(digits))
            self.assertEqual(len(labels), len(center.STRIPS[b]))

    def test_graph_damage(self):
        case = (10, "00001110001", "00111010011", 0)
        folder = Path(__file__).resolve().parents[1]/"build/native"
        with executable("temporal_center", bin_dir=(folder if (folder/"temporal_center").is_file()
                                                     else None)) as binary:
            data = subprocess.check_output([binary], text=True, input=" ".join(map(str, case))+"\n")
        stats = center.verify(case, data)
        self.assertEqual((stats["vertices"], stats["edges"]), (84, 308))
        lines = data.splitlines()
        with self.assertRaisesRegex(ValueError, "uncovered child"):
            center.verify(case, "\n".join(lines[:-2]+["END"]))
        for bad in (lines[:-1], lines+["0 0"], lines[:-1]+lines[-2:]):
            with self.assertRaises(ValueError):
                center.verify(case, "\n".join(bad))
        with self.assertRaisesRegex(ValueError, "initial walk"):
            center.verify((*case[:-1], 1), data)
