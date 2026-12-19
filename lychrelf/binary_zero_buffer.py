"""Positive finite exterior shadows and a conditional zero-buffer barrier.

These shadows are formal pairs of eventually-zero endpoint words. They are
not integers with an infinite middle, and they do not certify Lychrel numbers.
"""

from fractions import Fraction


def _natural(value, name):
    if type(value) is not int or value < 0:
        raise ValueError(f"{name} must be a nonnegative integer")


def reverse_width(value, width):
    _natural(value, "value")
    _natural(width, "width")
    if value >= 1 << width:
        raise ValueError("value does not fit width")
    answer = 0
    for _ in range(width):
        answer = 2*answer + value % 2
        value //= 2
    return answer


def radial_value(value):
    """Map integer bits n_i to the terminating fraction sum n_i/2**(i+1)."""
    _natural(value, "value")
    width = value.bit_length()
    return Fraction(reverse_width(value, width), 1 << width)


def radial_integer(value):
    """Invert radial_value on terminating dyadic fractions in [0, 1)."""
    value = Fraction(value)
    denominator = value.denominator
    if not 0 <= value < 1 or denominator & (denominator-1):
        raise ValueError("value must be a dyadic fraction in [0, 1)")
    return reverse_width(value.numerator, denominator.bit_length()-1)


def shadow_step(low, high_radial):
    _natural(low, "low")
    _natural(high_radial, "high_radial")
    if high_radial % 2 != 1:
        raise ValueError("the high radial word must start with digit one")
    total = radial_value(low) + radial_value(high_radial)
    overflow = int(total >= 1)
    target = low + high_radial, radial_integer(total / 2**overflow)
    return target, overflow


def shadow_orbit(low, high_radial, steps):
    _natural(steps, "steps")
    rows = []
    for index in range(steps):
        target, overflow = shadow_step(low, high_radial)
        rows.append({"step": index, "source": [low, high_radial],
                     "overflow": overflow, "target": list(target)})
        low, high_radial = target
    return rows


def family_state(index, doubled=False):
    if type(index) is not int or index < 4:
        raise ValueError("the proved family requires index >= 4")
    high = 3*((1 << index)-1)
    low = (1 << (index-2))*high
    return (2*low if doubled else low), high


def family_intermediates(index):
    low, high = family_state(index)
    return {"P": low+high, "Q": low-high,
            "R": 2*low+high,
            "S": 3*(1 << (2*index-1))-3*(1 << index)+3}


def guaranteed_gap(buffer_width):
    if type(buffer_width) is not int or buffer_width < 16:
        raise ValueError("the proved barrier requires buffer_width >= 16")
    return (buffer_width-14)//2


def buffered_integer(buffer_width, middle, middle_width):
    """Place arbitrary middle digits between the specified two endpoint blocks."""
    guaranteed_gap(buffer_width)
    _natural(middle, "middle")
    _natural(middle_width, "middle_width")
    if middle >= 1 << middle_width:
        raise ValueError("middle does not fit middle_width")
    high = 3 << (buffer_width-2)
    return (high << (buffer_width+middle_width)) + (middle << buffer_width) + 6


def buffer_controls():
    """Bounded deterministic controls; the all-width proof is in the document."""
    for width in (16, 17, 18, 24, 40, 80):
        for middle_width in range(11):
            limit = 1 << middle_width
            middles = (range(limit) if middle_width <= 6 else
                       sorted({0, 1, limit//3, limit//2, limit-1}))
            for middle in middles:
                yield width, middle_width, middle
