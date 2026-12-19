"""Exact arbitrary-gap middle-boundary closure and its projection barrier.

The graphs overapproximate an actual evolving finite middle. Their
all-width nonemptiness is not a compatible infinite numerical orbit.
"""

from collections import deque
import hashlib
import json

from .binary_buffer_return import return_walk
from .binary_middle_recurrence import inward_step
from .binary_overflow_schedule import component_certificate
from .binary_zero_buffer import reverse_width


class ClosureCap(RuntimeError):
    """A partial closure is never an exclusion certificate."""


def controls_for_rows(rows, width=7):
    controls = []
    for row in rows:
        low, high = row["source"]
        alpha = (low + reverse_width(high, width)) // (1 << width)
        h, delta = row["carry"], row["overflow"]
        top = high + reverse_width(low, width) + h
        controls.append((alpha, h, delta, top % 2 if delta else 0))
    return tuple(controls)


def variable_controls():
    rows = return_walk(7, 1)["raw_steps"]
    assert [row["part"] for row in rows[20:22]] == ["gap_loop", "gap_loop"]
    return (controls_for_rows(rows[:20]), controls_for_rows(rows[20:22]),
            controls_for_rows(rows[22:]))


def actual_gap_pair(middle, middle_width):
    """Exact actual-middle choice between the K loop and the K-to-J reset.

    This concerns the two-step pair only, not the following recovery.
    The formulas are uniform over every exterior width at least three.
    """
    if type(middle_width) is not int or middle_width < 0:
        raise ValueError("middle_width must be a nonnegative integer")
    modulus = 1 << middle_width
    if type(middle) is not int or not 0 <= middle < modulus:
        raise ValueError("middle does not fit its specified width")
    first_sum = middle + reverse_width(middle, middle_width)
    if first_sum < modulus:
        return {"kind": "first_carry_failure"}
    remainder = first_sum - modulus
    second_sum = remainder + reverse_width(remainder, middle_width) + 1
    reset = second_sum >= modulus
    return {"kind": "reset" if reset else "loop", "first_middle": remainder,
            "second_sum": second_sum,
            "middle": second_sum - modulus if reset else modulus + second_sum,
            "middle_width": middle_width + 1}


def actual_gap_controls():
    result = []
    for width in range(9):
        rows = [actual_gap_pair(middle, width) for middle in range(1 << width)]
        result.append({"middle_width": width, "cases": len(rows),
                       "kind_counts": {kind: sum(row["kind"] == kind for row in rows)
                                       for kind in ("first_carry_failure", "loop", "reset")},
                       "rows_sha256": hashlib.sha256(
                           json.dumps(rows, sort_keys=True).encode()).hexdigest()})
    return result


def image(width, states, controls):
    current = set(states)
    for control in controls:
        current = {target for state in current
                   for target, _ in inward_step(width, state, control)}
    return current


def loop_closure(width, initial, table, state_cap):
    """Compute the entire finite reflexive-transitive loop closure."""
    loop = variable_controls()[1]
    seen = set(initial)
    queue = deque(sorted(seen))
    while queue:
        state = queue.popleft()
        if state not in table:
            if len(table) >= state_cap:
                raise ClosureCap("more loop-source states are required than the declared cap")
            table[state] = image(width, {state}, loop)
        for target in sorted(table[state] - seen):
            seen.add(target)
            queue.append(target)
    return seen


def variable_targets(width, source, table, state_cap):
    prefix, _, suffix = variable_controls()
    start = image(width, {source}, prefix)
    closure = loop_closure(width, start, table, state_cap)
    targets = image(width, closure, suffix)
    return targets, [len(start), len(closure), len(targets)]


def pack_table(table):
    return [{"source": source, "targets": sorted(table[source])}
            for source in sorted(table)]


def variable_lifts(maximum_width=12, candidate_cap=1000, loop_state_cap=1000):
    if any(type(value) is not int or value < 1
           for value in (maximum_width, candidate_cap, loop_state_cap)):
        raise ValueError("width and resource caps must be positive integers")
    previous_states, previous_edges = [(0, 0)], {((0, 0), (0, 0))}
    layers, status, frontier = [], "width_cap_incomplete", None
    for width in range(1, maximum_width + 1):
        old_modulus = 1 << (width - 1)
        states = sorted((u + a * old_modulus, 2 * v + z)
                        for u, v in previous_states
                        for a in (0, 1) for z in (0, 1))
        if len(states) > candidate_cap:
            status = "candidate_cap_incomplete"
            frontier = {"width": width, "candidate_states": len(states)}
            break
        index = {state: i for i, state in enumerate(states)}
        table, edges, counts = {}, [], []
        try:
            for source_index, source in enumerate(states):
                targets, source_counts = variable_targets(width, source, table, loop_state_cap)
                counts.append(source_counts)
                for target in sorted(targets):
                    if target not in index:
                        continue
                    projected = ((source[0] % old_modulus, source[1] // 2),
                                 (target[0] % old_modulus, target[1] // 2))
                    if projected in previous_edges:
                        edges.append((source_index, index[target]))
        except ClosureCap:
            status = "loop_state_cap_incomplete"
            frontier = {"width": width, "candidate_states": len(states),
                        "evaluated_loop_sources": len(table),
                        "required_loop_sources_at_least": len(table) + 1,
                        "partial_layer_discarded": True}
            break
        components, ranks, retained, kept = component_certificate(len(states), edges)
        assert index[(0, 0)] in retained
        assert (index[(0, 0)], index[(0, 0)]) in kept
        layers.append({"width": width, "states": states, "edges": edges,
                       "source_image_counts": counts, "loop_table": pack_table(table),
                       "components": components, "component_ranks": ranks,
                       "retained_indices": retained})
        previous_states = [states[i] for i in retained]
        previous_edges = {(states[a], states[b]) for a, b in kept}
    if status == "width_cap_incomplete":
        frontier = {"width": maximum_width + 1,
                    "candidate_states": 4 * len(previous_states)}
    return {"maximum_width": maximum_width, "candidate_cap": candidate_cap,
            "loop_state_cap": loop_state_cap, "status": status,
            "frontier": frontier, "layers": layers}


def zero_gap_profile(width, loop_state_cap=1000):
    """Exact finite-width gap language, once the full loop closure closes."""
    prefix, loop, suffix = variable_controls()
    start = image(width, {(0, 0)}, prefix)
    table = {}
    try:
        closure = loop_closure(width, start, table, loop_state_cap)
    except ClosureCap:
        return {"width": width, "status": "loop_state_cap_incomplete",
                "loop_state_cap": loop_state_cap,
                "required_loop_sources_at_least": len(table) + 1}
    current = frozenset(start)
    seen, orbit, accepts = {}, [], []
    while current not in seen:
        if len(orbit) >= loop_state_cap:
            return {"width": width, "status": "subset_state_cap_incomplete",
                    "subset_state_cap": loop_state_cap}
        seen[current] = len(orbit)
        orbit.append(sorted(current))
        accepts.append((0, 0) in image(width, current, suffix))
        current = frozenset(target for state in current for target in table[state])
    preperiod = seen[current]
    return {"width": width, "status": "complete_finite_width_language",
            "loop_state_cap": loop_state_cap, "prefix_states": sorted(start),
            "closure_states": sorted(closure), "loop_table": pack_table(table),
            "subset_orbit": orbit, "accepts": accepts,
            "subset_preperiod": preperiod, "subset_period": len(orbit) - preperiod,
            "first_accepted_gap": next((i for i, accepted in enumerate(accepts) if accepted), None)}


def projected_walk(width, inserted_loops):
    """Project all carry-labelled edges to the fixed exterior width seven."""
    scale = 1 << (width - 7)
    rows = []
    for row in return_walk(width, inserted_loops)["raw_steps"]:
        low, high = row["source"]
        target_low, target_high = row["target"]
        carry = (high % scale + reverse_width(low >> 7, width - 7) + row["carry"]) // scale
        rows.append({"source": [low % 128, high // scale],
                     "target": [target_low % 128, target_high // scale],
                     "overflow": row["overflow"], "carry": carry})
    return rows


def projection_samples():
    samples = []
    for width in list(range(7, 25)) + [40, 64, 128]:
        for inserted in (0, 1, 3):
            rows = projected_walk(width, inserted)
            gap = 2 * (width - 7) + inserted
            expected = return_walk(7, gap)["raw_steps"]
            assert rows == [{key: row[key] for key in ("source", "target", "overflow", "carry")}
                            for row in expected]
            samples.append({"width": width, "inserted_loops": inserted,
                            "projected_inserted_loops": gap, "raw_steps": len(rows)})
    return samples


def residue_certificate():
    """Symbolic shadow terms: coefficient * 2**(slope*s+offset)."""
    return [
        {"name": "U_low", "minimum_s": 9, "terms": [(3, 2, -2), (-3, 1, -2)], "constant": 0, "residue": 0},
        {"name": "V_low", "minimum_s": 8, "terms": [(3, 2, -1), (-3, 1, -1)], "constant": 0, "residue": 0},
        {"name": "Z", "minimum_s": 7, "terms": [(3, 1, 0)], "constant": -3, "residue": 125},
        {"name": "P", "minimum_s": 9, "terms": [(3, 2, -2), (9, 1, -2)], "constant": -3, "residue": 125},
        {"name": "Q", "minimum_s": 9, "terms": [(3, 2, -2), (-15, 1, -2)], "constant": 3, "residue": 3},
        {"name": "R", "minimum_s": 8, "terms": [(3, 2, -1), (3, 1, -1)], "constant": -3, "residue": 125},
        {"name": "S", "minimum_s": 8, "terms": [(3, 2, -1), (-3, 1, 0)], "constant": 3, "residue": 3},
    ]


def build_certificate():
    prefix, loop, suffix = variable_controls()
    return {"schema": "binary-variable-returns-v1", "exterior_width": 7,
            "pair_language": "DADADD A^(6+k), k >= 0",
            "controls": {"prefix": prefix, "loop": loop, "suffix": suffix},
            "variable_lifts": variable_lifts(),
            "zero_gap_profiles": [zero_gap_profile(width) for width in range(1, 14)],
            "projection_samples": projection_samples(),
            "symbolic_residues": residue_certificate(),
            "actual_gap_pair_controls": actual_gap_controls(),
            "all_width_formal_self_loop": {
                "inward_width": "r >= 1", "state": [0, 0],
                "accepted_inserted_loops": "k >= 2*r",
                "actual_middle_realization_asserted": False}}
