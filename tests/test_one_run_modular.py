"""Necessary congruences checked against exhaustive modular solvability."""

import unittest

from lychrelf.one_run_modular import one_run_growth_congruence


class OneRunModularTests(unittest.TestCase):
    def test_exclusion_and_residue_classes_equal_direct_enumeration(self):
        for base in range(3, 19):
            modulus = base-1
            for period in range(1, 13):
                for digit in range(1, base-1):
                    if (2**period-1)*digit % modulus:
                        continue
                    for growth in range(1, period+1):
                        report = one_run_growth_congruence(base, digit, period, growth)
                        solutions = [n for n in range(modulus)
                                     if ((2**period-1)*n-growth*digit) % modulus == 0]
                        self.assertEqual(report["excluded"], not solutions)
                        self.assertEqual(report["excluded"], bool(growth % report["required_growth_multiple"]))
                        if solutions:
                            constraint = report["necessary_integer_residue_class"]
                            predicted = [n for n in range(modulus)
                                         if n % constraint["modulus"] == constraint["residue"]]
                            self.assertEqual(predicted, solutions)

    def test_six_base_period_twelve_alternating_cases_are_excluded(self):
        for digit in range(1, 5):
            report = one_run_growth_congruence(6, digit, 12, 6)
            self.assertTrue(report["excluded"])
            self.assertEqual(report["solvability_divisor"], 5)
            self.assertEqual(report["required_growth_multiple"], 5)
        allowed = [g for g in range(1, 13)
                   if not one_run_growth_congruence(6, 1, 12, g)["excluded"]]
        self.assertEqual(allowed, [5, 10])

    def test_known_base_four_family_passes(self):
        for digit in (1, 2):
            report = one_run_growth_congruence(4, digit, 6, 3)
            self.assertFalse(report["excluded"])
            self.assertIn("not_a_family_certificate", report["status"])

    def test_invalid_inputs(self):
        for args in ((2, 1, 1, 1), (6, 0, 4, 1), (6, 5, 4, 1),
                     (6, 1, 0, 1), (6, 1, 4, 0), (6, 1, 4, 5),
                     (6, 1, 2, 1), (True, 1, 4, 1)):
            with self.subTest(args=args), self.assertRaises(ValueError):
                one_run_growth_congruence(*args)


if __name__ == "__main__":
    unittest.main()
