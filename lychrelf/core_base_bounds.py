"""Explicit size bounds for the exact four-half-step returning-core architecture.

These are necessary conditions, not existence tests or bounds on arbitrary
Lychrel constructions. No floating-point arithmetic is used.
"""


def _positive_integer(value, name, minimum=1):
    if isinstance(value, bool) or not isinstance(value, int) or value < minimum:
        raise ValueError(f"{name} must be an integer at least {minimum}")


def strict_core_base_bound(width):
    """Every returning width-n core has base strictly below this integer."""
    _positive_integer(width, "width")
    return (13 * width + 3 * (width % 2)) << width


def maximum_possible_core_base(width):
    """Largest b=2 mod 4 below the proved bound; existence is not asserted."""
    return strict_core_base_bound(width) - 2


def minimum_width_from_base_size(base):
    """Necessary core width, or None when the known mod-four theorem excludes b.

The returned width is a lower bound only. A base that passes this bound
may have no returning core at any width.
"""
    _positive_integer(base, "base", 2)
    if base % 4 != 2:
        return None
    low, high = 1, base.bit_length()
    while low < high:
        middle = (low + high) // 2
        if base <= maximum_possible_core_base(middle):
            high = middle
        else:
            low = middle + 1
    return low
