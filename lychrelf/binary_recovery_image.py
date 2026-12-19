"""Exact recovery images constrain successive completed-return boundaries.

The DFA recognizes whole finite middles, including their center terminator.
Graph vertices use only its necessary extendibility condition. Graph edges
still allow every compatible high carry and are not asserted realizable.
"""
from .binary_flexible_returns import boundary_step, image
from .binary_guarded_returns import component_bounds
from .binary_output_language import encoded_dfa, transform
from .binary_overflow_schedule import component_certificate

RECOVERY = (("L", 0), ("R", 1), ("Z", 0), ("F", 0))


def recovery_automata():
    """Image of all finite fixed-width middles under the four recovery rows."""
    current = ([(0, 0, 0, 0, 1, 1, 1), (-1,) * 7], {1}, 0)
    stages = []
    for operation, alpha in RECOVERY:
        current, counts = transform(current, operation, alpha)
        stages.append({"operation": operation, "alpha": alpha,
                       "counts": counts, "automaton": encoded_dfa(current)})
    return current, stages


def boundary_state(dfa, state, width):
    """Read the known outer pairs; -1 means no finite image completion."""
    rows, _, current = dfa
    low, high = state
    for depth in range(width):
        symbol = ((low >> depth) & 1) + 2 * ((high >> (width - 1 - depth)) & 1)
        current = rows[current][symbol]
        if current < 0:
            return -1
    return current


def candidate_lifts(previous, width, dfa):
    modulus = 1 << (width - 1)
    choices = ((0, 0),) if width <= 3 else ((0, 0), (0, 1), (1, 0), (1, 1))
    raw = sorted((low + a * modulus, 2 * high + z)
                 for low, high in previous for a, z in choices)
    annotated = [(state, boundary_state(dfa, state, width)) for state in raw]
    return raw, [(state, q) for state, q in annotated if q >= 0]


def recovery_batch(dfa, gaps, maximum_width=21, candidate_cap=1000):
    """Complete inward graphs, stopping honestly at an admitted-state cap."""
    if (type(maximum_width) is not int or maximum_width < 1
            or type(candidate_cap) is not int or candidate_cap < 1):
        raise ValueError("positive width and candidate limits required")
    gaps = tuple(gaps)
    if not gaps or gaps != tuple(sorted(set(gaps))) or any(type(g) is not int or g < 0 for g in gaps):
        raise ValueError("distinct nonnegative gaps in increasing order required")
    prior_states, prior_edges = [(0, 0)], {((0, 0), (0, 0))}
    result = {"gaps": gaps, "maximum_width": maximum_width,
              "candidate_cap": candidate_cap, "layers": []}
    for width in range(1, maximum_width + 1):
        raw, admitted = candidate_lifts(prior_states, width, dfa)
        if len(admitted) > candidate_cap:
            return {**result, "status": "candidate_cap_incomplete", "frontier": {
                "width": width, "raw_lifts": len(raw), "candidate_states": len(admitted)}}
        states = [state for state, _ in admitted]
        index = {state: i for i, state in enumerate(states)}
        modulus = 1 << (width - 1)
        edges = []
        for i, source in enumerate(states):
            targets = set()
            for gap in gaps:
                targets.update(image(width, source, gap)[0])
            for target in sorted(targets):
                if target in index and ((source[0] % modulus, source[1] // 2),
                                        (target[0] % modulus, target[1] // 2)) in prior_edges:
                    edges.append((i, index[target]))
        parts, ranks, retained, internal = component_certificate(len(states), edges)
        result["layers"].append({"width": width, "raw_lift_count": len(raw),
            "states": states, "image_dfa_states": [q for _, q in admitted], "edges": edges,
            "components": parts, "component_ranks": ranks,
            "maximum_component_rank": max(ranks, default=0), "retained_indices": retained})
        prior_states = [states[i] for i in retained]
        prior_edges = {(states[a], states[b]) for a, b in internal}
        boundary_step.cache_clear()
        if not prior_states:
            bound = component_bounds(result["layers"])
            result.update(status="empty_recurrent_core", frontier=None,
                          required_middle_width=2 * width, image_guarded_return_bound=bound)
            if gaps in ((0,), (0, 1)):
                initial = 1 if gaps == (0,) else 2
                result.update(initial_unrestricted_returns=initial,
                              all_middle_return_bound=initial + bound)
            return result
    raw, admitted = candidate_lifts(prior_states, maximum_width + 1, dfa)
    return {**result, "status": "width_cap_incomplete", "frontier": {
        "width": maximum_width + 1, "raw_lifts": len(raw), "candidate_states": len(admitted)}}


def build_certificate():
    dfa, stages = recovery_automata()
    assert [stage["counts"]["minimal"] for stage in stages] == [5, 47, 108, 448]
    batches = [recovery_batch(dfa, gaps, maximum_width=(10 if gaps == (0,) else 21))
               for gaps in ((0,), (0, 1), (0, 1, 2), (0, 1, 2, 3))]
    assert [batch.get("all_middle_return_bound") for batch in batches] == [7, 51, None, None]
    return {"schema": "binary-recovery-image-v1", "stages": stages, "batches": batches,
            "guards_at_each_return_boundary": 3, "image_state_cap": 100000,
            "candidate_cap_applied_after_language_filter": True,
            "all_compatible_carries_retained": True, "finite_centers_in_image_language": True,
            "graph_edges_asserted_realizable": False, "palindrome_avoidance_assumed": False,
            "gap_two_or_larger_obstruction_asserted": False,
            "arbitrary_gap_infinite_return_exclusion_asserted": False,
            "control_rejected_guarded_multiple_of_24": [72, 10]}
