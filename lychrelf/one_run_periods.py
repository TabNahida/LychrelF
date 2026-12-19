"""All-boundary-width carry graphs for a fixed one-run cycle period.

The graph reads paired exterior digits for every phase simultaneously.
Overflowing transitions buffer one high digit for the next radial layer.
A path into the prescribed nonextreme bulk gives a whole symbolic family;
exhaustion excludes precisely the supplied period and overflow pattern.
See docs/one-run-period-automaton.md for the equivalence proof.
"""

from collections import deque
from fractions import Fraction
from itertools import product

from .one_run_boundaries import explore_one_run_boundaries, reverse_one_run_coefficients


def _validated(base, digits, overflow, max_states):
    if isinstance(base, bool) or not isinstance(base, int) or base < 3:
        raise ValueError("base must be an integer at least three")
    digits, overflow = tuple(digits), tuple(overflow)
    if not digits or len(digits) != len(overflow):
        raise ValueError("bulk digits and overflow bits must have the same positive length")
    if any(isinstance(d, bool) or not isinstance(d, int) or not 1 <= d <= base-2 for d in digits):
        raise ValueError("bulk digits must be nonextreme integers")
    if any(digits[(i+1) % len(digits)] != 2*d % (base-1) for i, d in enumerate(digits)):
        raise ValueError("bulk digits must form a closed doubling sequence modulo base-1")
    if any(isinstance(v, bool) or not isinstance(v, int) or v not in (0, 1) for v in overflow):
        raise ValueError("overflow entries must be integer bits")
    if not any(overflow):
        raise ValueError("a growing return requires at least one overflow")
    if isinstance(max_states, bool) or not isinstance(max_states, int) or max_states < 1:
        raise ValueError("max_states must be a positive integer")
    anchor = next((i+1) % len(digits) for i, bit in enumerate(overflow) if bit)
    return digits[anchor:] + digits[:anchor], overflow[anchor:] + overflow[:anchor], anchor


def _affine_boundary_edges(base, overflow, state, *, first_layer=False):
    """Solve one radial layer exactly; inputs are internal validated states.

    The last overflow bit must be one. State order is low carries, high
    carries, then buffered high digits at phases following an overflow.
    The affine solve eliminates the first low digit; all remaining ranges
    and both high/low column equations are checked explicitly.
    """
    period = len(overflow)
    low, high = state[:period], state[period:2*period]
    anchors = [i for i in range(period) if overflow[(i-1) % period]]
    buffered = dict(zip(anchors, state[2*period:]))
    if not overflow[-1] or 0 not in buffered:
        raise ValueError("rotate phases so the last transition overflows")
    for carry_bits in product((0, 1), repeat=2*period):
        next_low, next_high = carry_bits[:period], carry_bits[period:]
        lows, highs = [], []
        xa, xb = 1, 0
        for i in range(period):
            if i in buffered:
                ya, yb = 0, buffered[i]
            else:
                ya = lows[-1][0] + highs[-1][0]
                yb = lows[-1][1] + highs[-1][1] + next_high[i-1] - base*high[i-1]
            lows.append((xa, xb))
            highs.append((ya, yb))
            xa, xb = xa+ya, xb+yb+low[i]-base*next_low[i]
        if xa == 1:
            if xb:
                continue
            choices = range(base)
        else:
            first_digit, remainder = divmod(-xb, xa-1)
            if remainder or not 0 <= first_digit < base:
                continue
            choices = (first_digit,)
        for first_digit in choices:
            x = tuple(a*first_digit+c for a, c in lows)
            y = tuple(a*first_digit+c for a, c in highs)
            if (any(not 0 <= v < base for v in x)
                    or any(not int(first_layer) <= v < base for v in y)):
                continue
            output_high = tuple(x[i]+y[i]+next_high[i]-base*high[i] for i in range(period))
            if any(not 0 <= v < base for v in output_high):
                continue
            target = next_low + next_high + tuple(output_high[(i-1) % period] for i in anchors)
            mismatch = sum(int(x[i] != y[i]) << i for i in range(period))
            yield {"target_state": target, "mismatch_mask": mismatch,
                   "low_digits": x, "high_digits": y}


def boundary_edges(base, overflow, state, *, first_layer=False):
    """Enumerate edges by digits and high carries; low carries are forced.

    Choosing the first low digit and the next high carry at each phase
    determines all other digits in phase order. This visits at most
    base*2**period branches before range pruning, rather than 4**period
    complete carry assignments. The affine solver above is retained as
    an independent exact implementation for graph validation.
    """
    period = len(overflow)
    low, high = state[:period], state[period:2*period]
    anchors = [i for i in range(period) if overflow[(i-1) % period]]
    buffered = dict(zip(anchors, state[2*period:]))
    if not overflow[-1] or 0 not in buffered:
        raise ValueError("rotate phases so the last transition overflows")

    def advance(i, first_digit, x, y, cs, hs, buffers, xs, ys, mask):
        if not 0 <= x < base or not int(first_layer) <= y < base:
            return
        column = x+y
        cn, next_x = divmod(column+low[i], base)
        for hn in (0, 1):
            out = column+hn-base*high[i]
            if not 0 <= out < base:
                continue
            new_buffers = buffers+(out,) if overflow[i] else buffers
            new_xs, new_ys = xs+(x,), ys+(y,)
            new_mask = mask | (int(x != y) << i)
            if i == period-1:
                if next_x != first_digit:
                    continue
                target = cs+(cn,) + hs+(hn,) + new_buffers[-1:] + new_buffers[:-1]
                yield {"target_state": target, "mismatch_mask": new_mask,
                       "low_digits": new_xs, "high_digits": new_ys}
            else:
                next_y = buffered[i+1] if overflow[i] else out
                yield from advance(i+1, first_digit, next_x, next_y,
                                   cs+(cn,), hs+(hn,), new_buffers, new_xs, new_ys, new_mask)

    for first_digit in range(base):
        yield from advance(0, first_digit, first_digit, buffered[0], (), (), (), (), (), 0)


def _word_value(word, base):
    value = 0
    for digit in word:
        value = base*value + digit
    return value


def _certify_path(base, digits, overflow, path):
    """Independently pass the extracted digit words through coefficient APIs."""
    period, width = len(digits), len(path)
    phases, offset = [], 0
    for i, digit in enumerate(digits):
        prefix = [edge["high_digits"][i] for edge in path]
        suffix = [edge["low_digits"][i] for edge in path[::-1]]
        alpha = Fraction(digit, base-1)
        a = (_word_value(prefix, base)+alpha) * base**(width+offset)
        c = _word_value(suffix, base)-alpha*base**width
        phases.append({"phase": i, "prefix_digits_most_first": prefix, "bulk_digit": digit,
                       "run_length": {"parameter_coefficient": 1, "constant": offset},
                       "suffix_digits_most_first": suffix, "coefficients": [str(a), str(c)]})
        offset += overflow[i]
    for i, phase in enumerate(phases):
        a, c = map(Fraction, phase["coefficients"])
        proof = reverse_one_run_coefficients(base, a, c)
        ar, cr = map(Fraction, proof["reverse_coefficients"])
        expected = tuple(map(Fraction, phases[(i+1) % period]["coefficients"]))
        if i == period-1:
            expected = (expected[0]*base**offset, expected[1])
        assert (a+ar, c+cr) == expected
        assert proof["minimum_parameter"] <= 1
        phase["reverse_coefficients"] = [str(ar), str(cr)]
        phase["transition_verified"] = True
    certificate = explore_one_run_boundaries(base, *phases[0]["coefficients"],
                                              max_steps=period, min_k=1)
    assert certificate["status"] == "verified_one_run_boundary_family"
    assert certificate["minimum_parameter"] == 1
    return {"boundary_pair_width": width, "minimum_parameter": 1,
            "parameter": "k is any integer at least one",
            "phases": phases, "period": period, "parameter_growth": offset,
            "independent_coefficient_certificate": certificate}


def one_run_period_graph(base, bulk_digits, overflow, *, max_states=100000):
    """Search every boundary width at one fixed phase/overflow pattern.

    Exhaustion is an exact obstruction for this pattern. Hitting max_states
    gives an unresolved result. A found path is separately certified by
    the same-origin coefficient engine and yields a whole infinite family.
    """
    original_digits, original_overflow = tuple(bulk_digits), tuple(overflow)
    digits, overflow, rotation = _validated(base, original_digits, original_overflow, max_states)
    period = len(digits)
    anchors = [i for i in range(period) if overflow[(i-1) % period]]
    initial = (0,)*period + overflow + (1,)*len(anchors)
    bulk_carry = tuple(2*d // (base-1) for d in digits)
    bulk = bulk_carry + bulk_carry + tuple(digits[i] for i in anchors)
    complete_mask = (1 << period)-1
    keys, indexes, parents, rows = [], {}, [], []
    queue = deque()
    initial_edges = []
    limited = False

    def insert(state, mask, parent, edge):
        nonlocal limited
        key = (state, mask)
        if key in indexes:
            return indexes[key]
        if len(keys) >= max_states:
            limited = True
            return None
        index = len(keys)
        indexes[key] = index
        keys.append(key)
        parents.append((parent, edge))
        rows.append({"id": index, "state": state, "mismatch_mask": mask,
                     "expanded": False, "edges": []})
        queue.append(index)
        return index

    for edge in boundary_edges(base, overflow, initial, first_layer=True):
        target = insert(edge["target_state"], edge["mismatch_mask"], None, edge)
        if limited:
            break
        initial_edges.append({**edge, "target_id": target})
    accepting = None
    while queue and not limited:
        index = queue.popleft()
        state, mask = keys[index]
        if state == bulk and mask == complete_mask:
            accepting = index
            break
        for edge in boundary_edges(base, overflow, state):
            target = insert(edge["target_state"], mask | edge["mismatch_mask"], index, edge)
            if limited:
                break
            rows[index]["edges"].append({**edge, "target_id": target})
        if not limited:
            rows[index]["expanded"] = True
    path = []
    if accepting is not None:
        cursor = accepting
        while cursor is not None:
            cursor, edge = parents[cursor]
            path.append(edge)
        path.reverse()
    exhausted = accepting is None and not limited
    result = {
        "status": ("verified_one_run_period_family" if accepting is not None else
                   "unresolved_state_limit" if limited else
                   "no_one_run_cycle_for_this_period_and_overflow_pattern"),
        "base": base, "period": period,
        "input_bulk_digits": original_digits, "input_overflow_pattern": original_overflow,
        "phase_rotation": rotation, "bulk_digits": digits, "overflow_pattern": overflow,
        "parameter_growth": sum(overflow), "buffered_phase_indexes": anchors,
        "state_fields": {"low_carry_slice": [0, period], "high_carry_slice": [period, 2*period],
                         "buffered_high_digits_start": 2*period},
        "initial_state": initial, "bulk_target_state": bulk, "required_mismatch_mask": complete_mask,
        "mathematical_state_bound_with_mismatch_masks": 8**period * base**sum(overflow),
        "requested_max_states": max_states, "reachable_state_mask_pairs": len(keys),
        "distinct_carry_buffer_states": len({state for state, _ in keys}),
        "initial_edges": initial_edges, "nodes": rows,
        "expanded_edges": sum(len(row["edges"]) for row in rows),
        "graph_exhausted": exhausted,
        "reachable_bulk_mismatch_masks": sorted({mask for state, mask in keys if state == bulk}),
        "boundary_width_bound": None,
        "scope": "the stated period, nonextreme bulk sequence, and overflow pattern; all finite boundary widths",
        "proof_document": "docs/one-run-period-automaton.md",
        "limitations": ["Other periods and bulk sequences require separate decisions.",
                        "A state-limit outcome is not a nonexistence certificate.",
                        "No general Lychrel nonexistence conclusion follows."],
    }
    if accepting is not None:
        result.update(accepting_node_id=accepting, accepting_path=path,
                      family=_certify_path(base, digits, overflow, path))
    return result
