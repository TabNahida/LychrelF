"""Reproduce exhaustive finite checks supporting the carry derivations.

Enumerate realizable symmetric pair-sum signatures, not every integer.
One canonical digit realization suffices because the output and carries
depend only on these pair sums. This check is not the universal proof;
see docs/carry-and-modular-analysis.md for that proof.
"""

import itertools
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.core import is_palindrome, reverse_add


def check(max_base=12, max_length=7):
    checked = 0
    binary_overflow = 0
    for base in range(2, max_base + 1):
        for length in range(1, max_length + 1):
            if length == 1:
                signatures = ((2 * d,) for d in range(1, base))
            else:
                domains = [range(1, 2 * base - 1)]
                domains += [range(2 * base - 1)] * (length // 2 - 1)
                if length % 2:
                    domains += [range(0, 2 * base - 1, 2)]
                signatures = itertools.product(*domains)
            for half in signatures:
                digits = [0] * length
                for i, pair_sum in enumerate(half[:length // 2]):
                    high = min(pair_sum, base - 1)
                    digits[length - 1 - i] = high
                    digits[i] = pair_sum - high
                if length % 2:
                    digits[length // 2] = half[-1] // 2
                step = reverse_add(digits, base)
                actual = is_palindrome(step.result)
                if not step.overflow:
                    expected = all(s < base for s in half)
                    assert actual == expected, (base, digits, "same_length")
                elif base >= 3:
                    expected = half[0] == base + 1 and all(s in (0, base + 1) for s in half)
                    assert actual == expected, (base, digits, "overflow")
                else:
                    binary_overflow += 1
                checked += 1
    return {"status": "finite_checks_passed", "bases": [2, max_base],
            "lengths": [1, max_length], "realizable_pair_sum_signatures": checked,
            "binary_overflow_cases_excluded_from_special_criterion": binary_overflow,
            "proof": "docs/carry-and-modular-analysis.md"}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
