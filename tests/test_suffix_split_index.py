"""Controls for all-length Lucas indexing and exact split-column bounds."""

import unittest

from lychrelf.suffix_split_index import lucas_numerator, lucas_u, split_index_bound


class SplitIndexTests(unittest.TestCase):
    def test_lucas_factorizations_and_positive_norms(self):
        for t in range(1, 45):
            u, following = lucas_u(t), lucas_u(t+1)
            v = 2*following-u
            self.assertEqual(lucas_u(2*t), u*v)
            self.assertEqual(v*v+15*u*u, 4**(t+1))
            A, B = following-2*u, following+2*u
            self.assertEqual(lucas_u(2*t+1), A*B)
            self.assertEqual(5*A*A+3*B*B, 8*4**t)

    def test_canonical_rows_match_lucas_indices(self):
        for parity in ("odd", "even"):
            for length in range(2, 11):
                a, c = (-1, 4) if parity == "odd" else (-7, -2)
                for _ in range(length-(parity == "even")):
                    a, c = -3*a+2*c, -2*a-4*c
                self.assertEqual((2*a+8*c) % 15, 0)
                for r in (-31, 0, 17):
                    d = 4*r-(2*a+8*c)//15
                    values = [a+10*c+16*d, 9*a+26*c+64*d, 49*a+170*c+256*d]
                    for n in range(3, 31):
                        values.append(64*values[-3]+12*values[-2]-3*values[-1])
                    self.assertEqual(values, [lucas_numerator(length, parity, r, n) for n in range(31)])

    def test_every_sampled_split_value_obeys_the_bound(self):
        for length in range(2, 10):
            for parity in ("odd", "even"):
                scale = 4**length//(8 if parity == "odd" else 16)
                for r in (-scale, 0, scale):
                    for n in range(25):
                        B = abs(lucas_numerator(length, parity, r, n))
                        bound = split_index_bound(length, parity, r, B)
                        self.assertIsNotNone(bound)
                        self.assertLessEqual(n, bound["maximum_index"])
                        self.assertGreater(bound["first_excluded_left_hand_side"], bound["right_hand_side"])

    def test_nonsquare_column_is_left_unresolved(self):
        self.assertIsNone(split_index_bound(7, "odd", 1, 10**12))
        self.assertIsNone(split_index_bound(7, "even", 1, 10**12))


if __name__ == "__main__":
    unittest.main()
