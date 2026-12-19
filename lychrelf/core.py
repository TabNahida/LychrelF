"""Exact reverse-and-add arithmetic with explicit carries.

Digits are stored least significant first.  A representation is canonical:
it is nonempty, every digit lies in ``range(base)``, and the highest digit
is nonzero unless the entire representation is ``(0,)``.  In particular,
numbers ending in zero are valid and retain that zero during reversal.
"""

from dataclasses import dataclass
from typing import Iterable


def _validate_base(base: int) -> None:
    if not isinstance(base, int) or isinstance(base, bool):
        raise TypeError("base must be an integer")
    if base < 2:
        raise ValueError("base must be at least 2")


def _validated_digits(digits: Iterable[int], base: int) -> tuple[int, ...]:
    _validate_base(base)
    values = tuple(digits)
    if not values:
        raise ValueError("digits must not be empty")
    for digit in values:
        if not isinstance(digit, int) or isinstance(digit, bool):
            raise TypeError("each digit must be an integer")
        if not 0 <= digit < base:
            raise ValueError("each digit must satisfy 0 <= digit < base")
    if len(values) > 1 and values[-1] == 0:
        raise ValueError("the highest digit must be nonzero")
    return values


def digits_from_int(n: int, base: int) -> tuple[int, ...]:
    """Convert a nonnegative integer to canonical least-first digits."""
    _validate_base(base)
    if not isinstance(n, int) or isinstance(n, bool):
        raise TypeError("n must be an integer")
    if n < 0:
        raise ValueError("n must be nonnegative")
    if n == 0:
        return (0,)
    digits = []
    while n:
        n, digit = divmod(n, base)
        digits.append(digit)
    return tuple(digits)


def int_from_digits(digits: Iterable[int], base: int) -> int:
    """Convert canonical least-first digits to a nonnegative integer."""
    values = _validated_digits(digits, base)
    n = 0
    for digit in reversed(values):
        n = n * base + digit
    return n


def format_digits(digits: Iterable[int], base: int) -> str:
    """Display digits highest first; use space-separated digits above base 36."""
    values = _validated_digits(digits, base)
    if base <= 36:
        alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"
        return "".join(alphabet[digit] for digit in reversed(values))
    return " ".join(str(digit) for digit in reversed(values))


def is_palindrome(digits: Iterable[int]) -> bool:
    """Return whether a digit sequence equals its reversal.

    This predicate is independent of the base and does not validate a
    representation.  Arithmetic entry points perform that validation.
    """
    values = tuple(digits)
    return values == values[::-1]


@dataclass(frozen=True)
class Step:
    """One exact addition and its carry certificate.

    For an input of length L, ``carries`` contains c_0 through c_L,
    including the initial zero and the final carry.  An output digit
    introduced by the final carry does not introduce another carry entry.
    """

    digits: tuple[int, ...]
    result: tuple[int, ...]
    carries: tuple[int, ...]

    @property
    def overflow(self) -> bool:
        """Whether the addition introduces a new highest digit."""
        return bool(self.carries[-1])


def reverse_add(digits: Iterable[int], base: int) -> Step:
    """Compute n + reverse_base(n), recording every carry exactly."""
    values = _validated_digits(digits, base)
    result = []
    carries = [0]
    for digit, reflected in zip(values, reversed(values)):
        carry, output = divmod(digit + reflected + carries[-1], base)
        result.append(output)
        carries.append(carry)
    if carries[-1]:
        result.append(carries[-1])
    return Step(values, tuple(result), tuple(carries))
