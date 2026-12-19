"""Exact folded language of fixed-width reverse-add-plus-one images.

Leading zeros are retained. The four carry states form a deterministic
recognizer, with an exact product formula for the number of preimages.
Every normalized recurrent shell core belongs to this language.
"""


def image_carry_step(base, low, high, carries):
    """Return (next_carries, pair_preimage_count), or None for rejection."""
    left, right = carries
    difference = high - low + left + base * right
    next_left, next_right = divmod(difference, base)
    if next_left not in (0, 1) or next_right not in (0, 1):
        return None
    pair_sum = low - left + base * next_left
    if not 0 <= pair_sum <= 2 * base - 2:
        return None
    choices = min(pair_sum, base - 1) - max(0, pair_sum - base + 1) + 1
    return (next_left, next_right), choices


def image_center(base, digit, carries):
    """Check an odd center; digit=None denotes an even, empty center."""
    left, right = carries
    if digit is None:
        return left == right
    doubled = digit - left + base * right
    return doubled % 2 == 0 and 0 <= doubled <= 2 * base - 2


def incremented_reverse_add_preimage_count(value, base, width):
    """Count z of the given width with z+R_width(z)+1=value, without overflow."""
    if any(isinstance(x, bool) or not isinstance(x, int) for x in (value, base, width)):
        raise TypeError("value, base, and width must be integers")
    if base < 2 or width < 0 or not 0 <= value < base**width:
        raise ValueError("base >= 2, width >= 0, and a value fitting width required")
    digits = []
    for _ in range(width):
        value, digit = divmod(value, base)
        digits.append(digit)
    carries, count = (1, 0), 1
    for depth in range(width // 2):
        transition = image_carry_step(base, digits[depth], digits[-1-depth], carries)
        if transition is None:
            return 0
        carries, choices = transition
        count *= choices
    center = digits[width // 2] if width % 2 else None
    return count if image_center(base, center, carries) else 0


def allowed_image_high_digits(base, low, carries):
    """Return every allowed matching high digit and the resulting carry pair."""
    result = []
    left, right = carries
    for next_left in (0, 1):
        for next_right in (0, 1):
            high = low - left - base * right + next_right + base * next_left
            if 0 <= high < base:
                transition = image_carry_step(base, low, high, carries)
                if transition is not None:
                    result.append((high, transition[0]))
    return tuple(result)
