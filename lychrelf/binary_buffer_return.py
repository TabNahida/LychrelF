"""All-width finite exterior returns near the positive binary shadow.

The return times escape with width. These local carry walks are not actual
integer cycles or a coherent recurrent trajectory at every precision.
"""

from .binary_zero_buffer import radial_value, reverse_width, shadow_step
from .exterior_block_lift import block_transition


def _check_width(width):
    if type(width) is not int or width < 7:
        raise ValueError("the return construction requires width >= 7")


def project_shadow(state, width):
    modulus = 1 << width
    x, z = state
    return x % modulus, reverse_width(z % modulus, width)


def shadow_carry(state, width):
    x, z = state
    return int(radial_value(x >> width)+radial_value(z >> width) >= 1)


def return_walk(width, inserted_loops=0):
    """Construct DADADD A**(2*width-8+inserted_loops) as raw block steps."""
    _check_width(width)
    if type(inserted_loops) is not int or inserted_loops < 0:
        raise ValueError("inserted_loops must be a nonnegative integer")
    modulus = 1 << width
    shadow, rows = (6, 3), []
    for _ in range(4*width-8):
        source = project_shadow(shadow, width)
        target_shadow, overflow = shadow_step(*shadow)
        target = project_shadow(target_shadow, width)
        carry = shadow_carry(shadow, width)
        assert block_transition(2, width, source, carry)[1:3] == (target, overflow)
        rows.append({"source": list(source), "target": list(target),
                     "overflow": overflow, "carry": carry, "part": "projected_shadow"})
        shadow = target_shadow
    state = project_shadow(shadow, width)
    assert state == (0, 3*modulus//4-1)
    for label, carries in ([('gap_loop', (1, 0))]*inserted_loops
                           + [('reset', (1, 1)), ('recovery', (0, 0))]):
        for carry in carries:
            source, target, overflow, _ = block_transition(2, width, state, carry)
            rows.append({"source": list(source), "target": list(target),
                         "overflow": overflow, "carry": carry, "part": label})
            state = target
    assert state == (6, 3*modulus//4)
    return {"width": width, "inserted_loops": inserted_loops,
            "double_gap": 2*width-8+inserted_loops,
            "raw_steps": rows, "shadow_terminal": list(shadow)}


def buffer_depth(state, width):
    x, y = state
    z = reverse_width(y, width)
    differences = (x ^ 6, z ^ 3)
    return min((value & -value).bit_length()-1 if value else width
               for value in differences)


def pair_carry_witness(width, source, target, first_overflow):
    """Return the lexicographically first raw carry pair for a local edge."""
    for h0 in (0, 1):
        first = block_transition(2, width, tuple(source), h0)
        if first[2] != first_overflow:
            continue
        for h1 in (0, 1):
            second = block_transition(2, width, first[1], h1)
            if second[2] == 1 and second[1] == tuple(target):
                return [h0, h1]
    raise ValueError("no local pair edge")
