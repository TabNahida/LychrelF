"""All-middle obstruction for visible binary returns with gaps zero or one.

The relations retain every compatible high carry, including the free
carry choices in F rows. They overapproximate each unretained center.
"""

from functools import lru_cache

from .binary_completed_returns import PREFIX, completed_return
from .binary_middle_recurrence import condensation_bound
from .binary_overflow_schedule import component_certificate
from .binary_zero_buffer import reverse_width


def operations(gap):
    if type(gap) is not int or gap < 0:
        raise ValueError("a nonnegative integer gap is required")
    return PREFIX + (("L", 0), ("P", 1)) * gap + (
        ("L", 0), ("R", 1), ("Z", 0), ("F", 0))


@lru_cache(None)
def boundary_step(width, state, operation, alpha):
    """All necessary inward successors, including both central carries."""
    if type(width) is not int or width < 1:
        raise ValueError("positive inward width required")
    modulus = 1 << width
    if len(state) != 2 or any(type(v) is not int or not 0 <= v < modulus for v in state):
        raise ValueError("both retained blocks must fit the width")
    if operation not in ("F", "Z", "L", "P", "R") or alpha not in (0, 1):
        raise ValueError("invalid middle operation")
    low, high = state
    next_low = (low + reverse_width(high, width) + alpha) % modulus
    result = set()
    for carry in (0, 1):
        total = high + reverse_width(low, width) + carry
        if operation in ("Z", "P") and total >= modulus:
            continue
        if operation in ("L", "R") and total < modulus:
            continue
        if operation == "F":
            next_high = total // 2
        elif operation == "Z":
            next_high = total
        elif operation == "L":
            next_high = total - modulus
        elif operation == "P":
            next_high = modulus // 2 + total // 2
        else:
            next_high = (total - modulus) // 2
        result.add((next_low, next_high))
    return tuple(sorted(result))


def image(width, source, gap):
    current = {source}
    counts = [1]
    for operation, alpha in operations(gap):
        current = {target for state in current
                   for target in boundary_step(width, state, operation, alpha)}
        counts.append(len(current))
    return current, counts


def certificate_for_gaps(gaps=(0, 1), maximum_width=21, candidate_cap=1000):
    gaps = tuple(gaps)
    if not gaps or gaps != tuple(sorted(set(gaps))):
        raise ValueError("gaps must be distinct nonnegative integers in order")
    for gap in gaps:
        operations(gap)
    if any(type(v) is not int or v < 1 for v in (maximum_width, candidate_cap)):
        raise ValueError("positive width and candidate limits required")
    previous_states, previous_edges = [(0, 0)], {((0, 0), (0, 0))}
    layers, frontier, status = [], None, "width_cap_incomplete"
    for width in range(1, maximum_width + 1):
        previous_modulus = 1 << (width - 1)
        states = sorted((low + a * previous_modulus, 2 * high + z)
                        for low, high in previous_states
                        for a in (0, 1) for z in (0, 1))
        if len(states) > candidate_cap:
            status = "candidate_cap_incomplete"
            frontier = {"width": width, "candidate_states": len(states)}
            break
        index = {state: i for i, state in enumerate(states)}
        edges, counts = [], []
        for source_index, source in enumerate(states):
            targets, source_counts = set(), []
            for gap in gaps:
                reachable, phase_counts = image(width, source, gap)
                targets.update(reachable)
                source_counts.append(phase_counts)
            counts.append(source_counts)
            for target in sorted(targets):
                if target not in index:
                    continue
                projection = ((source[0] % previous_modulus, source[1] // 2),
                              (target[0] % previous_modulus, target[1] // 2))
                if projection in previous_edges:
                    edges.append((source_index, index[target]))
        components, ranks, retained, kept = component_certificate(len(states), edges)
        layers.append({"width": width, "states": states, "edges": edges,
                       "phase_reachable_counts_by_gap": counts,
                       "components": components, "component_ranks": ranks,
                       "retained_indices": retained,
                       "maximum_component_rank": max(ranks, default=0)})
        previous_states = [states[i] for i in retained]
        previous_edges = {(states[a], states[b]) for a, b in kept}
        if not previous_states:
            status = "empty_recurrent_core"
            break
    if status == "width_cap_incomplete":
        frontier = {"width": maximum_width + 1, "candidate_states": 4 * len(previous_states)}
    result = {"gaps": gaps, "maximum_width": maximum_width,
              "candidate_cap": candidate_cap, "status": status,
              "frontier": frontier, "layers": layers}
    if status == "empty_recurrent_core":
        bound = 0
        for layer in reversed(layers):
            layer["deeper_path_bound"] = bound
            bound, distances = condensation_bound(layer, bound)
            layer["supported_path_bound"] = bound
            layer["condensation_weighted_distances"] = distances
        required = 2 * len(layers)
        minimum_growth = 16 + min(gaps)
        transient = (required + minimum_growth - 1) // minimum_growth
        result["uniform_bound"] = {
            "required_middle_width": required, "minimum_growth_per_return": minimum_growth,
            "initial_returns_for_disjointness": transient,
            "maximum_returns_after_disjointness": bound,
            "maximum_consecutive_visible_returns": transient + bound}
    return result


def small_initial_controls():
    """Exhaust the 2,047 initial middles of widths zero through ten."""
    rows = []
    for width in range(11):
        accepted = {"0": [], "1": []}
        for middle in range(1 << width):
            result = completed_return(middle, width, maximum_loops=1)
            if result["status"] == "completed":
                assert result["loops"] in (0, 1)
                accepted[str(result["loops"])].append(middle)
        rows.append({"width": width, "accepted_by_gap": accepted})
    assert all(not row["accepted_by_gap"]["0"] for row in rows)
    assert [(row["width"], row["accepted_by_gap"]["1"]) for row in rows
            if row["accepted_by_gap"]["1"]] == [(9, [28, 52, 88, 112])]
    return {"maximum_initial_width": 10, "initial_middles_checked": 2047,
            "palindrome_filter_used": False, "rows": rows}


def build_certificate():
    small = small_initial_controls()
    batches = [certificate_for_gaps((0,), 10), certificate_for_gaps((0, 1), 21)]
    for batch, initial in zip(batches, (1, 2)):
        broad = batch["uniform_bound"]
        batch["refined_initial_width_bound"] = {
            "initial_returns_for_disjointness": initial,
            "maximum_returns_after_disjointness": broad["maximum_returns_after_disjointness"],
            "maximum_consecutive_visible_returns": initial + broad["maximum_returns_after_disjointness"],
            "uses_complete_initial_width_controls_through": 10}
    return {"schema": "binary-flexible-returns-v1", "exterior_width": 7,
            "scope": "Every compatible high carry and arbitrary gap choices from the specified finite set",
            "batches": batches, "small_initial_controls": small,
            "unbounded_gap_obstruction_asserted": False,
            "nonpalindromicity_assumed": False}
