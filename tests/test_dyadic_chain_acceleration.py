import unittest
from fractions import Fraction

from lychrelf.dyadic_chain_acceleration import (
    base_residue, chain_state, max_loop_repetitions, terminal_state, exit_edges,
)


class DyadicChainAccelerationTests(unittest.TestCase):
    def test_unavailable_boundary_and_invalid_parameters(self):
        for base in (3, 4, 16, 26):
            self.assertIsNone(max_loop_repetitions(base))
            self.assertIsNone(terminal_state(base))
        for base in (True, 1, 2.0):
            with self.assertRaises(ValueError):
                max_loop_repetitions(base)
        with self.assertRaises(ValueError):
            chain_state(2, -1)

    def test_exact_failure_boundary(self):
        for base, count, state in ((2, 1, (0, 0)), (18, 0, (1, 11)),
                                   (130, 2, (25, 86)), (52866, 2, (10119, 35106))):
            self.assertEqual(max_loop_repetitions(base), count)
            self.assertEqual(chain_state(base, count), state)
            with self.assertRaises(ValueError):
                chain_state(base, count+1)

    def test_long_jump_matches_direct_digit_columns(self):
        base, modulus = base_residue(257)
        base += modulus
        p, t = Fraction(base-2, 16), Fraction(5*base-2, 8)
        for _ in range(257):
            # Recover the next state backwards from y, f, and z columns.
            y = p/2
            f = y+(base-1)-t
            z = f/2
            new_p = z-p
            for digit in (p, y, f, z, new_p):
                self.assertEqual(digit.denominator, 1)
                self.assertTrue(0 <= digit < base)
            p, t = new_p, f
        self.assertEqual(chain_state(base, 257), (p, t))

    def test_exact_residue_partition(self):
        # Every domain has exactly one legal lift among the next four.
        for n in range(12):
            residue, modulus = base_residue(n)
            lifts = [residue+j*modulus for j in range(4)]
            self.assertEqual(sum(max_loop_repetitions(b) >= n+1 for b in lifts), 1)
            self.assertTrue(all(max_loop_repetitions(b) >= n for b in lifts))

    def test_exit_boundary_cases(self):
        self.assertEqual([row["carries"] for row in exit_edges(2, 0)],
                         [[0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 1, 1, 1, 0, 0]])
        self.assertEqual(exit_edges(2, 1),
                         [{"carries": [0, 1, 0, 0, 1, 1, 0, 0], "state": [0, 1]}])
        self.assertEqual(len(exit_edges(18, 0)), 4)


if __name__ == "__main__":
    unittest.main()
