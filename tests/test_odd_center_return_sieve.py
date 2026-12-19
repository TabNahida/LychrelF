"""Independent checks of the arithmetic sieve and graph-cut interpretation."""
import unittest

from lychrelf.auxiliary_stationary_rays import q_step, realize, root_cycle
from lychrelf.odd_center_return_sieve import (
    arithmetic_cycles, forced_target, path_bound, uncovered_cycles,
)


class CenterReturnSieveTests(unittest.TestCase):
    def test_Q_affine_congruence_on_retained_words(self):
        for base in (7, 11, 15, 19, 23):
            for width in range(1, 4):
                for value in range(base**width):
                    nxt = q_step(value, width, base)
                    if nxt is not None:
                        self.assertEqual((nxt[0]-4*value-1) % (base-1), 0)

    def test_padding_sum_and_literal_radial_value(self):
        for base in (147, 515, 2291):
            word = [row['input_symbol'] for row in root_cycle(base)]
            self.assertEqual(sum(word) % (base//2), 0)
            for center in (0, 1, base-1, base+1):
                value, _ = realize(word, center, 3, base)
                self.assertEqual((value-center) % (base//2), 0)

    def test_forced_targets_by_direct_geometric_sum(self):
        # Compute the affine time map without modular division by three.
        for base, pairs in ((11, 3), (15, 7), (147, 42), (2291, 264)):
            m = base//2
            for label in range(1, 2*m, 2):
                residue = (2*label*(base+1)+1) % m
                for _ in range(2*pairs):
                    residue = (4*residue+1) % m
                targets = [u for u in range(1, 2*m, 2)
                           if (2*u*(base+1)+1) % m == residue]
                self.assertEqual(targets, [forced_target(base, pairs, label)])

    def test_partition_and_nonedge_scope(self):
        cycles = arithmetic_cycles(147, 42)
        self.assertEqual(sorted(map(len, cycles)), [1]+[3]*24)
        self.assertEqual(sorted(t for c in cycles for t in c), list(range(1, 146, 2)))
        cuts = [cycle[0] for cycle in cycles]
        self.assertFalse(uncovered_cycles(147, 42, cuts))
        self.assertEqual(path_bound(147, 42, cuts), 2)
        self.assertEqual(len(uncovered_cycles(147, 42, cuts[1:])), 1)
        self.assertIsNone(path_bound(147, 42, cuts[1:]))
        self.assertEqual(path_bound(147, 42, range(1, 146, 2)), 0)

    def test_cut_path_bound_against_literal_graph_walks(self):
        base, pairs = 23, 3
        labels = list(range(1, 22, 2))
        for mask in range(1 << len(labels)):
            absent = {t for i, t in enumerate(labels) if mask & (1 << i)}
            longest = 0
            for start in labels:
                seen, current = set(), start
                while current not in absent and current not in seen:
                    seen.add(current)
                    current = forced_target(base, pairs, current)
                if current in seen:
                    longest = None
                    break
                longest = max(longest, len(seen))
            self.assertEqual(path_bound(base, pairs, absent), longest)

    def test_invalid_arithmetic_domains(self):
        for base, pairs in ((7, 3), (13, 3), (True, 3), (147, 2)):
            with self.assertRaises(ValueError):
                arithmetic_cycles(base, pairs)
        with self.assertRaises(ValueError):
            forced_target(147, 42, 0)
        with self.assertRaises(ValueError):
            uncovered_cycles(147, 42, [2])


if __name__ == '__main__':
    unittest.main()
