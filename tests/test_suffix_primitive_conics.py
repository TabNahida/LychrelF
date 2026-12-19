import unittest

from lychrelf.suffix_primitive_conics import canonical_conic, center_row


class PrimitiveConicTests(unittest.TestCase):
    def test_boundary_and_negative_constant(self):
        row = canonical_conic((-1, 4, -2, 2), 0, "odd")
        self.assertEqual(row["primitive_conic_coefficients"][-1], -800)
        self.assertEqual(row["primitive_odd_constant"], 25)
        self.assertEqual(row["raw_conic_content"], 225)

    def test_known_exception_constant(self):
        row = canonical_conic((1451, 3346, -2494, 11689), 5, "odd")
        self.assertEqual(row["primitive_odd_constant"], 226646125)

    def test_noncanonical_inputs_are_rejected(self):
        for form, length, parity in [((-2, 8, -4, 4), 0, "odd"),
                                     ((-1, 4, -2, 3), 0, "odd"),
                                     ((-7, -2, 0, 0), 0, "even")]:
            with self.assertRaises(ValueError):
                canonical_conic(form, length, parity)
        with self.assertRaises(ValueError):
            center_row(True, "odd")


if __name__ == "__main__":
    unittest.main()
