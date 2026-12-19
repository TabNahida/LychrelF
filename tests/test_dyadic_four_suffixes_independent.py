"""Focused regression checks for independently reconstructed suffix controls."""

from importlib.util import module_from_spec, spec_from_file_location
from copy import deepcopy
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("four_suffix_audit", ROOT/"scripts/validate_dyadic_four_suffixes.py")
audit = module_from_spec(spec)
spec.loader.exec_module(audit)


class FourSuffixTests(unittest.TestCase):
    def test_formal_bit_map_respects_even_carry_copy_constraints(self):
        cells, baseline, increments = audit.symbolic_columns(3, "even")
        self.assertEqual(len(cells), 14)
        for selected in (0, 1, 8, 17, 1234, 2**14-1):
            path = [[0]*8 for _ in range(3)]
            path[0][4] = 1
            for i, group in enumerate(cells):
                for depth, bit in group:
                    path[depth][bit] = (selected >> i) & 1
            path[-1][:4] = [path[-2][j] for j in (1, 0, 3, 2)]
            form = audit.direct_form(tuple(map(tuple, path)), "even")
            expected = list(baseline)
            for i, change in enumerate(increments):
                if (selected >> i) & 1:
                    expected[2] += change[0]
                    expected[3] += change[1]
            self.assertEqual(form, tuple(expected))

    def test_subset_sum_multiplicities_include_zero_and_colliding_bits(self):
        counts, sizes = audit.compressed_counts((2, 1, 5, -5), [(0, 0), (1, -1), (1, -1)])
        self.assertEqual(dict(counts), {(5, -5): 2, (6, -6): 4, (7, -7): 2})
        self.assertEqual(sizes, [1, 2, 3])

    def test_numeric_known_even_suffix_and_illegal_boundary(self):
        base, old = 2, audit.LOOP
        p, t = audit.hierarchy_state(base, 0)
        suffix = ["00011100", "00111101", "00101110", "00011100"]
        for word in suffix:
            edge = audit.numeric_edge(p, t, old, tuple(map(int, word)), base)
            self.assertIsNotNone(edge)
            (p, t, old), _, _, even = edge
        self.assertTrue(even)
        self.assertIsNone(audit.chain_limit(18+1))
        self.assertEqual(audit.chain_limit(2), 1)

    def test_normalized_conic_is_reconstructed_after_pair_scaling(self):
        form = (-7, -2, 2, -2)
        pairs = audit.initial_pairs(form)
        polynomial, conic = audit.norm_and_conic(form)
        for n, (c, d) in enumerate(pairs):
            e = 4**n
            self.assertEqual(sum(a*b for a, b in zip(conic, (c*c, c*d, d*d, c*e, d*e, e*e))), 0)
        scaled = tuple(7*x for x in form)
        _, normalized = audit.norm_and_conic(scaled, 7)
        self.assertEqual(normalized, conic)

    def test_inherited_binary_witnesses_replay_and_corruption_rejects(self):
        summary = audit.verify_short_prerequisite()
        self.assertEqual(summary["replayed_binary_witnesses"], 2)
        old = json.loads((ROOT/"results/dyadic_short_suffixes.json").read_text())
        row = old["accepted"][0]
        wrong = deepcopy(row["integer_witness"])
        wrong["stages"][-1]["image_value"] = "35"
        with self.assertRaises(AssertionError):
            audit.verify_witness(wrong, row["repetitions"], row["suffix"], row["parity"])


if __name__ == "__main__":
    unittest.main()
