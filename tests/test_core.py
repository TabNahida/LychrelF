"""Cross-check the digit engine against independent integer arithmetic."""

from dataclasses import FrozenInstanceError
import unittest

from lychrelf.core import (
    digits_from_int,
    format_digits,
    int_from_digits,
    is_palindrome,
    reverse_add,
)


def integer_reversal(n: int, base: int) -> int:
    """Independent reference: accumulate an integer, without the digit API."""
    reversed_n = 0
    while n:
        reversed_n = reversed_n * base + n % base
        n //= base
    return reversed_n


class CoreTests(unittest.TestCase):
    def test_exhaustive_small_integers_and_carry_certificates(self):
        for base in range(2, 17):
            for n in range(500):
                with self.subTest(base=base, n=n):
                    digits = digits_from_int(n, base)
                    self.assertEqual(int_from_digits(digits, base), n)
                    self.assertEqual(
                        is_palindrome(digits), n == integer_reversal(n, base)
                    )
                    step = reverse_add(digits, base)
                    expected = n + integer_reversal(n, base)
                    self.assertEqual(int_from_digits(step.result, base), expected)
                    self.assertEqual(step.digits, digits)
                    self.assertIsInstance(step.digits, tuple)
                    self.assertIsInstance(step.result, tuple)
                    self.assertIsInstance(step.carries, tuple)
                    length = len(digits)
                    self.assertEqual(len(step.carries), length + 1)
                    self.assertEqual(step.carries[0], 0)
                    self.assertTrue(all(c in (0, 1) for c in step.carries))
                    for i in range(length):
                        self.assertEqual(
                            digits[i] + digits[length - 1 - i] + step.carries[i],
                            step.result[i] + base * step.carries[i + 1],
                        )
                    self.assertEqual(step.overflow, bool(step.carries[-1]))
                    self.assertEqual(len(step.result), length + int(step.overflow))
                    if step.overflow:
                        self.assertEqual(step.result[-1], 1)

    def test_zero_and_trailing_zeros(self):
        self.assertEqual(digits_from_int(0, 10), (0,))
        zero = reverse_add((0,), 10)
        self.assertEqual(zero.result, (0,))
        self.assertEqual(zero.carries, (0, 0))
        self.assertFalse(zero.overflow)
        for n, expected in ((10, 11), (1200, 1221), (1000, 1001)):
            with self.subTest(n=n):
                digits = digits_from_int(n, 10)
                self.assertEqual(digits[0], 0)
                self.assertEqual(int_from_digits(reverse_add(digits, 10).result, 10), expected)

    def test_196_trajectory(self):
        digits = digits_from_int(196, 10)
        for expected in (887, 1675, 7436, 13783, 52514, 94039, 187088):
            digits = reverse_add(digits, 10).result
            self.assertEqual(int_from_digits(digits, 10), expected)
            self.assertFalse(is_palindrome(digits))

    def test_binary_22_trajectory(self):
        digits = digits_from_int(22, 2)
        self.assertEqual(format_digits(digits, 2), "10110")
        for expected in (35, 84, 105, 180, 225, 360, 405, 744, 837, 1488, 1581):
            digits = reverse_add(digits, 2).result
            self.assertEqual(int_from_digits(digits, 2), expected)
            self.assertFalse(is_palindrome(digits))

    def test_known_carry_sequence_and_immutability(self):
        step = reverse_add([7, 8, 8], 10)
        self.assertEqual(step.digits, (7, 8, 8))
        self.assertEqual(step.result, (5, 7, 6, 1))
        self.assertEqual(step.carries, (0, 1, 1, 1))
        self.assertTrue(step.overflow)
        with self.assertRaises(FrozenInstanceError):
            step.result = (0,)

    def test_formatting(self):
        for base, digits, expected in (
            (2, (0, 1, 1), "110"),
            (10, (0,), "0"),
            (16, (15, 10, 1), "1AF"),
            (36, (35, 10), "AZ"),
            (37, (36, 0, 1), "1 0 36"),
            (100, (99, 42), "42 99"),
        ):
            with self.subTest(base=base):
                self.assertEqual(format_digits(digits, base), expected)

    def test_large_integer_and_large_base(self):
        n = 10**200 + 12345678901234567890
        for base in (2, 10, 37, 10**30):
            with self.subTest(base=base):
                digits = digits_from_int(n, base)
                self.assertEqual(int_from_digits(digits, base), n)
                self.assertEqual(
                    int_from_digits(reverse_add(digits, base).result, base),
                    n + integer_reversal(n, base),
                )

    def test_iterable_input_is_materialized(self):
        self.assertEqual(int_from_digits(iter((3, 2, 1)), 10), 123)
        self.assertEqual(format_digits(iter((3, 2, 1)), 10), "123")
        self.assertEqual(reverse_add(iter((3, 2, 1)), 10).result, (4, 4, 4))
        self.assertTrue(is_palindrome(iter((1, 2, 1))))

    def test_invalid_base(self):
        for base, error in ((-2, ValueError), (0, ValueError), (1, ValueError),
                            (2.0, TypeError), ("10", TypeError), (True, TypeError)):
            for function, argument in ((digits_from_int, 10), (int_from_digits, (1,)),
                                       (format_digits, (1,)), (reverse_add, (1,))):
                with self.subTest(base=base, function=function.__name__):
                    with self.assertRaises(error):
                        function(argument, base)

    def test_invalid_integer(self):
        for n, error in ((-1, ValueError), (1.5, TypeError), ("12", TypeError),
                         (True, TypeError)):
            with self.subTest(n=n):
                with self.assertRaises(error):
                    digits_from_int(n, 10)

    def test_invalid_digits(self):
        for digits, error in (((), ValueError), ((0, 0), ValueError),
                              ((1, 0), ValueError), ((-1,), ValueError),
                              ((10,), ValueError), ((1.0,), TypeError),
                              ((True,), TypeError), (("1",), TypeError)):
            for function in (int_from_digits, format_digits, reverse_add):
                with self.subTest(digits=digits, function=function.__name__):
                    with self.assertRaises(error):
                        function(digits, 10)


if __name__ == "__main__":
    unittest.main()
