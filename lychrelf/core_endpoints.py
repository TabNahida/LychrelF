"""Necessary endpoint conditions for indefinite normalized core dynamics.

The all-width proofs are in docs/core-endpoint-dynamics.md. These checks
are only obstructions; passing them does not certify a returning core.
"""


def _validate(value, base, width):
    for item, name in ((base, "base"), (width, "width"), (value, "value")):
        if isinstance(item, bool) or not isinstance(item, int):
            raise TypeError(f"{name} must be an integer")
    if base < 2 or width < 0 or not 0 <= value < base**width:
        raise ValueError("base >= 2, width >= 0, and 0 <= value < base**width required")


def normalize_core(value, base, width):
    """Remove every leading-maximum/trailing-zero pair, retaining width."""
    _validate(value, base, width)
    removed = 0
    while width >= 2 and value % base == 0:
        high_place = base**(width - 1)
        if value // high_place != base - 1:
            break
        value = (value - (base - 1) * high_place) // base
        width -= 2
        removed += 1
    return value, width, removed


def endpoint_ladder(base):
    """Return all possible last digits of an indefinitely surviving core.

    The input must already be a normalized core-map image, or a member
    of a normalized return cycle. An arbitrary initial core need not
    satisfy this condition before its first map.
    """
    _validate(0, base, 0)
    digit = (base + 1) // 2
    result = [digit]
    while digit > 1:
        digit = (digit + 1) // 2
        result.append(digit)
    return tuple(result)


def recurrent_endpoint_candidate(value, base, width):
    """Test necessary endpoints after stripping padding from a return core."""
    value, width, _ = normalize_core(value, base, width)
    if width == 0:
        return False
    low = value % base
    high = value // base**(width - 1)
    return low in endpoint_ladder(base) and high in (low - 1, low)


def forbidden_digit_step_bound(base, digit):
    """Bound successful steps before failure for a positive forbidden digit.

    This does not require the leading endpoint condition. It applies
    directly to any nonempty core with this last digit. A None result
    means the last digit alone supplies no bound. If the result is k,
    at most k successive core maps can be defined; the next must fail.
    """
    _validate(digit, base, 1)
    if digit == 0 or digit in endpoint_ladder(base):
        return None
    threshold = (base + 1) // 2
    steps = 0
    while digit <= threshold:
        digit = 2 * digit - 1
        steps += 1
    return steps
