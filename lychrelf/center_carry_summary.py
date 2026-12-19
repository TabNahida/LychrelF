"""Exact finite spatial interfaces for two fixed-width reversal additions.

Digits are low-first and retained leading zeroes matter. A center summary
contains the outgoing first carry and both outgoing second carries, for
each incoming first carry. This is a spatial interface, not a state that
can in general be advanced through time without retaining the center.
"""
from dataclasses import dataclass
from typing import Optional


CarrySummary = tuple[int, int, int, int, int, int]


def _base(base):
    if type(base) is not int or base < 2:
        raise ValueError('base must be an integer at least two')


def _summary(summary):
    result = tuple(summary)
    if len(result) != 6 or any(type(bit) is not int or bit not in (0, 1) for bit in result):
        raise ValueError('a carry summary must contain six integer bits')
    return result


def _pairs(pair_sums, base):
    result = tuple(pair_sums)
    if any(type(a) is not int or not 0 <= a <= 2*base-2 for a in result):
        raise ValueError('radial sums must be integers in 0,...,2*base-2')
    return result


def empty_summary() -> CarrySummary:
    """The width-zero center passes each incoming carry through."""
    return (0, 0, 1, 1, 0, 1)


def digit_summary(digit, base) -> CarrySummary:
    """Summarize a retained width-one center."""
    _base(base)
    if type(digit) is not int or not 0 <= digit < base:
        raise ValueError('the center digit must lie in 0,...,base-1')
    result = []
    for alpha in (0, 1):
        epsilon, value = divmod(2*digit+alpha, base)
        result.extend((epsilon, 2*value//base, (2*value+1)//base))
    return tuple(result)


def wrap_summary(pair_sum, inner_summary, base) -> CarrySummary:
    """Add an outer digit pair using only its sum and the inner interface.

For a realizable center summary the result is its exact wrapped summary,
for every legal splitting of pair_sum into two digits. Six-bit tables
are accepted without checking realizability in this particular base.
"""
    _base(base)
    pair_sum, = _pairs((pair_sum,), base)
    inner = _summary(inner_summary)
    result = []
    for alpha in (0, 1):
        gamma, low = divmod(pair_sum+alpha, base)
        epsilon, high = divmod(pair_sum+inner[3*gamma], base)
        u = low+high
        result.append(epsilon)
        for beta in (0, 1):
            delta = (u+beta)//base
            result.append((u+inner[3*gamma+1+delta])//base)
    return tuple(result)


def summary_from_radial(pair_sums, middle_digit, base) -> CarrySummary:
    """Summarize exterior-to-interior genuine pairs and an optional middle.

middle_digit=None denotes even retained width; an integer digit denotes
odd retained width. Pair sums alone determine the two-addition interface.
"""
    _base(base)
    pairs = _pairs(pair_sums, base)
    result = empty_summary() if middle_digit is None else digit_summary(middle_digit, base)
    for pair_sum in reversed(pairs):
        result = wrap_summary(pair_sum, result, base)
    return result


def summary_from_digits(digits, base) -> CarrySummary:
    """Summarize a low-first retained digit word, including an empty word."""
    _base(base)
    digits = tuple(digits)
    if any(type(d) is not int or not 0 <= d < base for d in digits):
        raise ValueError('digits must be integers in 0,...,base-1')
    radius = len(digits)//2
    pairs = (digits[j]+digits[-1-j] for j in range(radius))
    middle = digits[radius] if len(digits) % 2 else None
    return summary_from_radial(pairs, middle, base)


@dataclass(frozen=True)
class ExteriorQ:
    defined: bool
    first_carry: int
    output_pairs: Optional[tuple[int, ...]] = None
    low_digits: tuple[int, ...] = ()
    high_digits: tuple[int, ...] = ()
    final_carry: Optional[int] = None


def exterior_q(pair_sums, inner_summary, base) -> ExteriorQ:
    """Compute one exact Q exterior from p pairs and the remaining center.

The center must have the supplied summary. Both source and output pairs
are disjoint and ordered outside-in. When Q is defined, p source pairs
give exactly p output pairs, despite arbitrarily long neutral runs.
low_digits[j] and high_digits[j] are the second-addition digits at the
old width's positions j and n-1-j; final_carry is the new digit at n.
No successor-center summary is inferred or claimed.
"""
    _base(base)
    pairs = _pairs(pair_sums, base)
    suffixes = [_summary(inner_summary)]
    for pair_sum in reversed(pairs):
        suffixes.append(wrap_summary(pair_sum, suffixes[-1], base))
    suffixes.reverse()
    whole = suffixes[0]
    if whole[0]:
        return ExteriorQ(False, 1)
    alpha, beta = 0, 1
    low_digits, high_digits = [], []
    for j, pair_sum in enumerate(pairs):
        inner = suffixes[j+1]
        gamma, low = divmod(pair_sum+alpha, base)
        high = (pair_sum+inner[3*gamma]) % base
        u = low+high
        delta, low_out = divmod(u+beta, base)
        high_out = (u+inner[3*gamma+1+delta]) % base
        low_digits.append(low_out)
        high_digits.append(high_out)
        alpha, beta = gamma, delta
    final_carry = whole[2]
    output = tuple(low+(final_carry if j == 0 else high_digits[j-1])
                   for j, low in enumerate(low_digits))
    return ExteriorQ(True, 0, output, tuple(low_digits), tuple(high_digits), final_carry)
