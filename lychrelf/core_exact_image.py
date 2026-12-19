"""Exact F preimages and its padding-saturated folded image language.

The extra carry subset remembers the first reverse-add, which the
four-state H-image language deliberately forgets. Three padding pairs
saturate the possible starting states in every even base; one suffices
in odd bases. See docs/core-exact-image-language.md.
"""

from functools import lru_cache

from .core_image_language import allowed_image_high_digits, image_carry_step, image_center


def _validate(value, base, width):
    if any(isinstance(x, bool) or not isinstance(x, int) for x in (value, base, width)):
        raise TypeError("value, base, and width must be integers")
    if base < 2 or width < 0 or not 0 <= value < base**width:
        raise ValueError("base >= 2, width >= 0, and a value fitting width required")


def _digits(value, base, width):
    result = []
    for _ in range(width):
        value, digit = divmod(value, base)
        result.append(digit)
    return result


@lru_cache(maxsize=None)
def first_layer_options(base, pair_sum, state):
    """All (next_state, input_pair_sum, intermediate_low, intermediate_high).

The intermediate word z is complemented to t. The state carries belong
to t = c + R(c) + 1; pair_sum is z_low + z_high. c has a leading zero
only at the outermost pair, handled by the caller.
"""
    left, right = divmod(state, 2)
    answer = []
    for next_left in (0, 1):
        for next_right in (0, 1):
            difference = next_right + base*next_left - left - base*right
            if (pair_sum+difference) % 2:
                continue
            low = (pair_sum+difference)//2
            high = pair_sum-low
            if not (0 <= low < base and 0 <= high < base):
                continue
            input_sum = base-1-low-left+base*next_left
            if 0 <= input_sum <= 2*base-2:
                answer.append((2*next_left+next_right, input_sum, low, high))
    return tuple(answer)


@lru_cache(maxsize=None)
def advance_first_layer_mask(base, pair_sum, mask):
    result = 0
    for state in range(4):
        if mask >> state & 1:
            for target, _, _, _ in first_layer_options(base, pair_sum, state):
                result |= 1 << target
    return result


def saturated_initial_mask(base):
    """Exact union over all possible output-padding lengths."""
    if isinstance(base, bool) or not isinstance(base, int):
        raise TypeError("base must be an integer")
    if base < 2:
        raise ValueError("base must be at least two")
    return 15 if base % 2 == 0 else 6


def exact_image_step(base, low, high, state):
    """Advance (second_left, second_right, first_layer_subset), or reject."""
    left, right, mask = state
    second = image_carry_step(base, low, high, (left, right))
    if second is None:
        return None
    next_pair = second[0]
    pair_sum = low-left+base*next_pair[0]
    mask = advance_first_layer_mask(base, pair_sum, mask)
    return (next_pair[0], next_pair[1], mask) if mask else None


def exact_image_center(base, digit, state):
    left, right, mask = state
    if not image_center(base, digit, (left, right)):
        return False
    if digit is None:
        return bool(mask & 9)  # The two diagonal carry states.
    intermediate = (digit-left+base*right)//2
    complement = base-1-intermediate
    return any(mask >> first & 1 and image_center(base, complement, divmod(first, 2))
               for first in range(4))


def padding_saturated_core_image(value, base, width):
    """Whether E^s(word) has an exact F predecessor for some s >= 0.

For normalized words, this is exactly membership in the normalized
core-map image. No period or predecessor-width bound is imposed.
"""
    _validate(value, base, width)
    digits = _digits(value, base, width)
    state = (1, 0, saturated_initial_mask(base))
    for depth in range(width//2):
        state = exact_image_step(base, digits[depth], digits[-1-depth], state)
        if state is None:
            return False
    return exact_image_center(base, digits[width//2] if width % 2 else None, state)


def exact_image_words(base, width, first_lows=None):
    """Generate every accepted fixed-width word once, with optional endpoints.

first_lows restricts the least significant digit, including a one-digit
center. No recurrence, modular, or normalized-endpoint condition is
imposed unless the caller supplies it.
"""
    _validate(0, base, width)
    allowed = tuple(range(base)) if first_lows is None else tuple(sorted(set(first_lows)))
    if any(isinstance(d, bool) or not isinstance(d, int) or not 0 <= d < base for d in allowed):
        raise ValueError("first_lows must contain base digits")
    initial = (1, 0, saturated_initial_mask(base))

    def visit(depth, state, value):
        remaining = width-2*depth
        if remaining == 0:
            if exact_image_center(base, None, state):
                yield value
            return
        if remaining == 1:
            digits = allowed if depth == 0 else range(base)
            for digit in digits:
                if exact_image_center(base, digit, state):
                    yield value+digit*base**depth
            return
        low_options = allowed if depth == 0 else range(base)
        for low in low_options:
            for high, _ in allowed_image_high_digits(base, low, state[:2]):
                target = exact_image_step(base, low, high, state)
                if target is not None:
                    yield from visit(depth+1, target,
                                     value+low*base**depth+high*base**(width-1-depth))

    yield from visit(0, initial, 0)


def core_preimage_count(value, base, width):
    """Count exact F predecessors of width width-1, retaining leading zeros."""
    _validate(value, base, width)
    if width == 0:
        return 0
    digits = _digits(value, base, width)
    second_carries = (1, 0)
    counts = {2: 1}  # The first incremented addition also starts at (1, 0).
    for depth in range(width//2):
        second = image_carry_step(base, digits[depth], digits[-1-depth], second_carries)
        if second is None:
            return 0
        pair_sum = digits[depth]-second_carries[0]+base*second[0][0]
        next_counts = {}
        for state, count in counts.items():
            for target, input_sum, _, _ in first_layer_options(base, pair_sum, state):
                if depth == 0:
                    # The padded original complement has leading digit zero.
                    if input_sum >= base:
                        continue
                    choices = 1
                else:
                    choices = min(input_sum, base-1)-max(0, input_sum-base+1)+1
                next_counts[target] = next_counts.get(target, 0)+count*choices
        counts = next_counts
        second_carries = second[0]
    center = digits[width//2] if width % 2 else None
    if not image_center(base, center, second_carries):
        return 0
    if center is None:
        return counts.get(0, 0)+counts.get(3, 0)
    intermediate = (center-second_carries[0]+base*second_carries[1])//2
    complement = base-1-intermediate
    total = 0
    for state, count in counts.items():
        left, right = divmod(state, 2)
        if not image_center(base, complement, (left, right)):
            continue
        if width == 1 and (complement-left+base*right)//2 != 0:
            continue
        total += count
    return total
