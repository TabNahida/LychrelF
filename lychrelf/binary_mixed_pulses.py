"""Capped exact macro graphs for phase-labelled mixed binary pulse languages.

A=01 and D=11. Every macro permits D^r followed by any positive A power.
A cap discards its incomplete layer and never produces an exclusion.
"""

from collections import deque
from time import monotonic

from .binary_overflow_schedule import component_certificate
from .exterior_block_lift import block_transition


DEFAULT_CAPS = {"candidate_states": 10000, "pair_states": 100000,
                "pair_evaluations": 200000, "closure_visits": 5000000,
                "macro_edges": 200000, "seconds_per_layer": 10}


class PulseCapReached(Exception):
    pass


def bounded_mixed_lifts(phase_runs=((1,), (2,)), *, maximum_width=40, caps=None):
    """Retain all macro cycles, without fixing any gap or digit return period."""
    phase_runs = tuple(tuple(sorted(set(runs))) for runs in phase_runs)
    if not phase_runs or any(not runs or any(type(r) is not int or r < 0 for r in runs)
                             for runs in phase_runs):
        raise ValueError("each phase needs nonnegative integral D-run lengths")
    if type(maximum_width) is not int or maximum_width < 3:
        raise ValueError("maximum_width must be an integer at least three")
    limits = dict(DEFAULT_CAPS)
    if caps:
        if set(caps)-set(limits):
            raise ValueError("unknown cap")
        limits.update(caps)
    if any(type(v) not in (int, float) or v <= 0 for v in limits.values()):
        raise ValueError("all caps must be positive")
    layers, previous, frontier = [], [], None
    status, phases = "nonempty_at_width_limit", len(phase_runs)
    for width in range(3, maximum_width+1):
        started = monotonic()
        if width == 3:
            candidates = [(p, x, y) for p in range(phases)
                          for x in range(0, 8, 2) for y in range(4, 8)]
        else:
            candidates = sorted((p, x+a*(1 << (width-1)), 2*y+z)
                                for p, x, y in previous for a in (0, 1) for z in (0, 1))
        table, pair_states, edges = {}, set(), []
        visits, largest = 0, 0

        def check_time():
            if monotonic()-started > limits["seconds_per_layer"]:
                raise PulseCapReached("seconds_per_layer")

        def pair(state, first):
            check_time()
            key = (*state, first)
            if key in table:
                return table[key]
            if state not in pair_states and len(pair_states) >= limits["pair_states"]:
                raise PulseCapReached("pair_states")
            if len(table) >= limits["pair_evaluations"]:
                raise PulseCapReached("pair_evaluations")
            pair_states.add(state)
            targets = set()
            for h0 in (0, 1):
                _, middle, delta, _ = block_transition(2, width, state, h0)
                if delta != first:
                    continue
                for h1 in (0, 1):
                    _, target, delta, _ = block_transition(2, width, middle, h1)
                    if delta == 1:
                        targets.add(target)
            table[key] = tuple(sorted(targets))
            return table[key]

        try:
            if len(candidates) > limits["candidate_states"]:
                raise PulseCapReached("candidate_states")
            index = {state: i for i, state in enumerate(candidates)}
            for source, (phase, x, y) in enumerate(candidates):
                for run in phase_runs[phase]:
                    after_d = {(x, y)}
                    for _ in range(run):
                        after_d = {target for middle in sorted(after_d) for target in pair(middle, 1)}
                    reached = {target for middle in sorted(after_d) for target in pair(middle, 0)}
                    pending = deque(sorted(reached))
                    while pending:
                        check_time()
                        if visits >= limits["closure_visits"]:
                            raise PulseCapReached("closure_visits")
                        visits += 1
                        for target in pair(pending.popleft(), 0):
                            if target not in reached:
                                reached.add(target)
                                pending.append(target)
                    largest = max(largest, len(reached))
                    for tx, ty in sorted(reached):
                        target = ((phase+1) % phases, tx, ty)
                        if target in index:
                            if len(edges) >= limits["macro_edges"]:
                                raise PulseCapReached("macro_edges")
                            edges.append((source, index[target], run))
            edges.sort()
            check_time()
            components, ranks, retained, _ = component_certificate(len(candidates), edges)
            check_time()
            statistics = {"candidate_states": len(candidates), "macro_edges": len(edges),
                          "pair_states": len(pair_states), "pair_evaluations": len(table),
                          "closure_visits": visits, "largest_positive_closure": largest,
                          "retained_states": len(retained)}
            layers.append({"width": width, "states": candidates,
                           "pair_table": [[*key, list(targets)] for key, targets in sorted(table.items())],
                           "edges": edges, "components": components, "component_ranks": ranks,
                           "retained_indices": retained, "statistics": statistics})
            previous = [candidates[i] for i in retained]
            if not previous:
                status = "empty_recurrent_core"
                break
        except PulseCapReached as error:
            status = "cap_incomplete"
            frontier = {"width": width, "cap": str(error), "candidate_states": len(candidates),
                        "pair_states_completed": len(pair_states), "pair_evaluations_completed": len(table),
                        "macro_edges_so_far": len(edges), "closure_visits_completed": visits,
                        "elapsed_seconds": monotonic()-started}
            break
    if status == "nonempty_at_width_limit":
        frontier = {"width": maximum_width+1, "candidate_states": 4*len(previous)}
    return {"phase_runs": phase_runs, "maximum_width": maximum_width, "caps": limits,
            "gap_language": "Every positive finite A power, by exhaustive reachability.",
            "status": status, "unexpanded_frontier": frontier, "layers": layers,
            "cap_semantics": "Checked within pair expansion, closure queues and edge insertion, and before/after SCC processing. Incomplete layers are discarded."}
