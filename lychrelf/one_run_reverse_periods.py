"""Reverse radial carry graphs for fixed-period one-run families.

The predecessor equations are derived in docs/one-run-reverse-automaton.md.
All digits and carries are enumerated exactly; no boundary-width bound is
introduced by reversing the graph.
"""

from collections import deque

from .one_run_periods import _validated


def boundary_predecessors(base, overflow, target_state, *, first_layer=False):
    """Enumerate all labelled radial edges into ``target_state``.

    Work backwards around the phase cycle. At an overflowing phase the
    outgoing high digit is supplied by a target buffer. Otherwise it is
    the already chosen high digit at the following phase. The incoming
    low carry is then forced by the chosen outgoing high carry.
    """
    period = len(overflow)
    next_low = target_state[:period]
    next_high = target_state[period:2*period]
    anchors = [i for i in range(period) if overflow[(i-1) % period]]
    buffered = dict(zip(anchors, target_state[2*period:]))
    if not overflow[-1] or 0 not in buffered:
        raise ValueError("rotate phases so the last transition overflows")
    low, high, xs, ys = [[0]*period for _ in range(4)]

    def retreat(i, first_digit, following_x, following_y):
        out = buffered[(i+1) % period] if overflow[i] else following_y
        for old_high in (0, 1):
            total = out-next_high[i]+base*old_high
            old_low = following_x-total+base*next_low[i]
            if old_low not in (0, 1):
                continue
            low[i], high[i] = old_low, old_high
            choices = (first_digit,) if i == 0 else range(base)
            for x in choices:
                y = total-x
                if not int(first_layer) <= y < base:
                    continue
                xs[i], ys[i] = x, y
                if i:
                    yield from retreat(i-1, first_digit, x, y)
                else:
                    state = tuple(low)+tuple(high)+tuple(ys[j] for j in anchors)
                    mismatch = sum(int(xs[j] != ys[j]) << j for j in range(period))
                    yield {"source_state": state, "mismatch_mask": mismatch,
                           "low_digits": tuple(xs), "high_digits": tuple(ys)}

    for first_digit in range(base):
        yield from retreat(period-1, first_digit, first_digit, None)


def reverse_one_run_period_graph(base, bulk_digits, overflow, *, max_states=100000):
    """Exhaust the unmarked backward component of the stable bulk.

    An exhausted component with no canonical exterior entry is a complete
    obstruction. A reachable exterior entry or a state limit is reported
    without making a claim about nonpalindromicity.
    """
    original_digits, original_overflow = tuple(bulk_digits), tuple(overflow)
    digits, overflow, rotation = _validated(base, original_digits, original_overflow, max_states)
    period = len(digits)
    anchors = [i for i in range(period) if overflow[(i-1) % period]]
    initial = (0,)*period + overflow + (1,)*len(anchors)
    bulk_carry = tuple(2*d // (base-1) for d in digits)
    bulk = bulk_carry+bulk_carry+tuple(digits[i] for i in anchors)
    states, indexes = [bulk], {bulk: 0}
    queue = deque([0])
    rows, limited, entries = [], False, []
    while queue and not limited:
        index = queue.popleft()
        state = states[index]
        row = {"id": index, "state": state, "expanded": False, "predecessors": []}
        rows.append(row)
        for edge in boundary_predecessors(base, overflow, state):
            source = edge["source_state"]
            if source not in indexes:
                if len(states) >= max_states:
                    limited = True
                    break
                indexes[source] = len(states)
                states.append(source)
                queue.append(indexes[source])
            source_id = indexes[source]
            row["predecessors"].append({**edge, "source_id": source_id})
            if source == initial and all(edge["high_digits"]):
                entries.append({**edge, "target_id": index})
        row["expanded"] = not limited
    exhausted = not limited
    return {
        "status": ("unresolved_state_limit" if limited else
                   "canonical_exterior_reaches_bulk_nonpalindromicity_not_checked" if entries else
                   "no_one_run_cycle_for_this_period_and_overflow_pattern"),
        "base": base, "period": period,
        "input_bulk_digits": original_digits, "input_overflow_pattern": original_overflow,
        "phase_rotation": rotation, "bulk_digits": digits, "overflow_pattern": overflow,
        "parameter_growth": sum(overflow), "buffered_phase_indexes": anchors,
        "initial_state": initial, "bulk_target_state": bulk,
        "requested_max_states": max_states, "reverse_reachable_states": len(states),
        "expanded_nodes": sum(row["expanded"] for row in rows),
        "expanded_edges": sum(len(row["predecessors"]) for row in rows),
        "graph_exhausted": exhausted, "canonical_exterior_entries": entries,
        "nodes": rows, "boundary_width_bound": None,
        "mismatch_masks_tracked": False,
        "scope": "the stated period, nonextreme bulk sequence, and overflow pattern; all finite boundary widths",
        "proof_document": "docs/one-run-reverse-automaton.md",
        "limitations": ["Other periods and bulk sequences require separate decisions.",
                        "A state-limit outcome is not a nonexistence certificate.",
                        "An exterior entry alone does not prove nonpalindromicity."]}
