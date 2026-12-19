"""An arbitrary-gap carry-language reduction for actual completed returns.

The finite boundary relation is a relaxation. Its Cartesian support does
not construct an actual infinite orbit or an infinite sequence of returns.
"""
from collections import deque
import hashlib
import json

from .binary_completed_returns import PREFIX, completed_return
from .binary_flexible_returns import certificate_for_gaps
from .binary_zero_buffer import reverse_width

WIDTH = 3
STATES = tuple((u, v) for u in range(8) for v in range(8))
INDEX = {state: i for i, state in enumerate(STATES)}
LOOP = (("L", 0), ("P", 1))
SUFFIX = (("L", 0), ("R", 1), ("Z", 0), ("F", 0))


def labeled_step(state, operation, alpha):
    u, v = state
    low = (u + reverse_width(v, 3) + alpha) % 8
    rows = []
    for central in (0, 1):
        total = v + reverse_width(u, 3) + central
        high_carry = total // 8
        if operation in ("Z", "P") and high_carry:
            continue
        if operation in ("L", "R") and not high_carry:
            continue
        high = {"F": total // 2, "Z": total, "L": total - 8,
                "P": 4 + total // 2, "R": (total - 8) // 2}[operation]
        rows.append((INDEX[(low, high)], central, high_carry))
    return rows


def tables():
    return {operation + str(alpha): [labeled_step(state, operation, alpha) for state in STATES]
            for operation, alpha in sorted(set(PREFIX + LOOP + SUFFIX))}


def image(table, starts, operations, forced=None):
    current = set(starts)
    for phase, (operation, alpha) in enumerate(operations):
        edges = table[operation + str(alpha)]
        current = {target for source in current for target, _, high in edges[source]
                   if forced is None or phase not in forced or high == forced[phase]}
    return current


def closure(adjacency, starts):
    reached = set(starts)
    pending = deque(sorted(reached))
    while pending:
        for target in adjacency[pending.popleft()]:
            if target not in reached:
                reached.add(target)
                pending.append(target)
    return reached


def viable_carries(table, starts, operations, accepting):
    forward = [set(starts)]
    for operation in operations:
        forward.append(image(table, forward[-1], (operation,)))
    backward = set(accepting) & forward[-1]
    masks = [set() for _ in operations]
    for phase in range(len(operations) - 1, -1, -1):
        operation, alpha = operations[phase]
        edges, previous = table[operation + str(alpha)], set()
        for source in forward[phase]:
            for target, _, high in edges[source]:
                if target in backward:
                    masks[phase].add(high)
                    previous.add(source)
        backward = previous
    return [sorted(values) for values in masks]


def graph_digest(states, edges):
    return hashlib.sha256(json.dumps({"states": states, "edges": edges},
                                    sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def gap_two_probe():
    result = certificate_for_gaps((2,), 40, 1000)
    return {"gaps": [2], "maximum_width": 40, "candidate_cap": 1000,
            "status": result["status"], "frontier": result["frontier"],
            "layers": [{"width": row["width"], "candidates": len(row["states"]),
                        "edges": len(row["edges"]), "retained": len(row["retained_indices"]),
                        "complete_graph_sha256": graph_digest(row["states"], row["edges"])}
                       for row in result["layers"]],
            "uniform_bound_asserted": False}


def build_certificate():
    table = tables()
    loop = [sorted(image(table, {s}, LOOP)) for s in range(64)]
    closures = [sorted(closure(loop, {s})) for s in range(64)]
    reset = [image(table, {s}, SUFFIX) for s in range(64)]
    macro = []
    for source in range(64):
        entry = image(table, {source}, PREFIX)
        waits = set().union(*(set(closures[s]) for s in entry)) if entry else set()
        targets = set().union(*(reset[s] for s in waits)) if waits else set()
        macro.extend((source, target) for target in sorted(targets))
    sources, targets = sorted({a for a, _ in macro}), sorted({b for _, b in macro})
    core = sorted(set(sources) & set(targets))
    assert macro == [(a, b) for a in sources for b in targets]
    assert (len(sources), len(targets), len(core), len(macro)) == (24, 9, 7, 216)
    core_set = set(core)
    can_finish = {s for s in range(64) if any(reset[t] & core_set for t in closures[s])}
    prefix_carries = viable_carries(table, core, PREFIX, can_finish)
    entry = image(table, core, PREFIX)
    waiting_sources = set().union(*(set(closures[s]) for s in entry))
    suffix_carries = viable_carries(table, waiting_sources, SUFFIX, core)
    expected = [[0]] * 7 + [[1]] * 10 + [[0, 1], [1], [0]]
    assert prefix_carries == expected and suffix_carries == [[1], [1], [0], [0]]
    profiles = []
    for bit in (0, 1):
        initial = image(table, core, PREFIX, {17: bit})
        current, seen, orbit, accepts = initial, {}, [], []
        while tuple(sorted(current)) not in seen:
            key = tuple(sorted(current))
            seen[key] = len(orbit)
            orbit.append(sorted(current))
            accepts.append(bool(set().union(*(reset[s] for s in current)) & core_set) if current else False)
            current = image(table, current, LOOP)
        preperiod = seen[tuple(sorted(current))]
        relation = []
        for source in core:
            start = image(table, {source}, PREFIX, {17: bit})
            reached = set().union(*(set(closures[s]) for s in start)) if start else set()
            dest = set().union(*(reset[s] for s in reached)) if reached else set()
            relation.extend((source, target) for target in sorted(dest & core_set))
        assert relation == [(a, b) for a in core for b in core]
        profiles.append({"carry_17": bit, "subset_orbit": orbit, "accepts": accepts,
                         "preperiod": preperiod, "period": len(orbit) - preperiod,
                         "internal_macro_edges": relation})
    controls = []
    for middle, width in ((1260, 14), (44, 11), (16, 10)):
        result = completed_return(middle, width, 2)
        assert result["status"] == "completed" and result["nonpalindromic"]
        controls.append({"middle": middle, "width": width, "gap": result["loops"],
                         "seed": str((96 << (width + 7)) + (middle << 7) + 6),
                         "final_middle": result["final_middle"], "final_width": result["final_width"],
                         "prefix_carries": [row["carry"] for row in result["prefix"]["trace"]],
                         "recovery_carries": result["recovery"]["recovery_high_carries"],
                         "nonpalindromic": True})
    return {"schema": "binary-return-carry-language-v1", "inward_width": 3,
            "states": STATES, "operation_tables": table, "loop_adjacency": loop,
            "complete_loop_closures": closures, "macro_edges": macro,
            "source_indices": sources, "target_indices": targets, "core_indices": core,
            "prefix_carry_sets_on_internal_returns": prefix_carries,
            "suffix_carry_sets_on_internal_returns": suffix_carries,
            "carry_17_gap_languages": profiles, "actual_controls": controls,
            "fixed_gap_two_probe": gap_two_probe(),
            "actual_infinite_completed_returns_asserted": False,
            "all_gap_two_returns_excluded": False}
