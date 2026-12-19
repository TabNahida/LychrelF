"""All-length obstruction for repeating one prescribed binary return.

Only the fixed width-seven carry-labelled return is treated. Arbitrarily
varying return gaps and other exterior walks remain outside this result.
"""

from .binary_buffer_return import return_walk
from .binary_overflow_schedule import component_certificate
from .binary_zero_buffer import reverse_width


def prescribed_controls():
    """Return (low carry, high carry, overflow, inserted middle bit)."""
    controls = []
    for row in return_walk(7)["raw_steps"]:
        low, high = row["source"]
        alpha = (low + reverse_width(high, 7)) // 128
        h, delta = row["carry"], row["overflow"]
        top = high + reverse_width(low, 7) + h
        controls.append((alpha, h, delta, top % 2 if delta else 0))
    return tuple(controls)


def inward_step(width, state, control):
    """All inward-boundary successors, retaining the free central carry.

    The middle's retained low and high blocks each have ``width`` bits.
    They must be disjoint for necessity for an actual finite middle.
    """
    if type(width) is not int or width < 1:
        raise ValueError("width must be a positive integer")
    modulus = 1 << width
    low, high = state
    if any(type(value) is not int or not 0 <= value < modulus
           for value in state):
        raise ValueError("both inward blocks must have the requested width")
    alpha, h, delta, inserted = control
    if any(bit not in (0, 1) for bit in control) or (not delta and inserted):
        raise ValueError("invalid binary control")
    next_low = (low + reverse_width(high, width) + alpha) % modulus
    result = []
    for carry in (0, 1):
        total = high + reverse_width(low, width) + carry
        if total // modulus != h:
            continue
        remainder = total % modulus
        next_high = (inserted * (modulus // 2) + remainder // 2
                     if delta else remainder)
        result.append(((next_low, next_high), carry))
    return tuple(result)


def return_targets(width, source, controls=None):
    """Exact finite relational composition, without a middle-size search."""
    controls = prescribed_controls() if controls is None else controls
    current = {tuple(source)}
    phase_counts = [len(current)]
    for control in controls:
        current = {target for state in current
                   for target, _ in inward_step(width, state, control)}
        phase_counts.append(len(current))
    return current, phase_counts


def condensation_bound(layer, deeper_bound):
    """Bound a supported path using exact condensation longest paths.

    Each run internal to a cyclic component lifts to the next layer.
    Each edge between components consumes one return and cannot recur.
    """
    membership = {state: index for index, component in enumerate(layer["components"])
                  for state in component}
    cyclic = {membership[state] for state in layer["retained_indices"]}
    outgoing = [set() for _ in layer["components"]]
    for source, target in layer["edges"]:
        a, b = membership[source], membership[target]
        if a != b:
            outgoing[a].add(b)
    costs = [deeper_bound if index in cyclic else 0
             for index in range(len(outgoing))]
    distances = list(costs)
    for source in sorted(range(len(outgoing)),
                         key=lambda index: layer["component_ranks"][index]):
        for target in outgoing[source]:
            distances[target] = max(distances[target],
                                    distances[source] + 1 + costs[target])
    return max(distances, default=0), distances


def recurrence_certificate(maximum_width=10, candidate_cap=1000):
    """Lift every recurrent return, with explicit incomplete statuses."""
    if type(maximum_width) is not int or maximum_width < 1:
        raise ValueError("maximum_width must be a positive integer")
    if type(candidate_cap) is not int or candidate_cap < 1:
        raise ValueError("candidate_cap must be a positive integer")
    controls = prescribed_controls()
    previous_states, previous_edges = [(0, 0)], {((0, 0), (0, 0))}
    layers, bound_product, status = [], 1, "width_cap_incomplete"
    frontier = None
    for width in range(1, maximum_width + 1):
        old_modulus = 1 << (width - 1)
        states = sorted((low + a * old_modulus, 2 * high + z)
                        for low, high in previous_states
                        for a in (0, 1) for z in (0, 1))
        if len(states) > candidate_cap:
            status = "candidate_cap_incomplete"
            frontier = {"width": width, "candidate_states": len(states)}
            break
        indices = {state: i for i, state in enumerate(states)}
        edges, counts = [], []
        for source_index, source in enumerate(states):
            targets, phase_counts = return_targets(width, source, controls)
            counts.append(phase_counts)
            for target in sorted(targets):
                if target not in indices:
                    continue
                parent_edge = ((source[0] % old_modulus, source[1] // 2),
                               (target[0] % old_modulus, target[1] // 2))
                if parent_edge in previous_edges:
                    edges.append((source_index, indices[target]))
        components, ranks, retained, kept = component_certificate(len(states), edges)
        maximum_rank = max(ranks, default=0)
        bound_product *= maximum_rank + 1
        layers.append({"width": width, "states": states, "edges": edges,
                       "phase_reachable_counts": counts,
                       "components": components, "component_ranks": ranks,
                       "retained_indices": retained,
                       "maximum_component_rank": maximum_rank})
        previous_states = [states[i] for i in retained]
        previous_edges = {(states[a], states[b]) for a, b in kept}
        if not previous_states:
            status = "empty_recurrent_core"
            break
    if status == "width_cap_incomplete":
        frontier = {"width": maximum_width + 1,
                    "candidate_states": 4 * len(previous_states)}
    result = {"schema": "binary-middle-recurrence-v1", "exterior_width": 7,
              "pair_word": "DADADD A^6", "raw_period": 24,
              "growth_per_return": 16, "controls": controls,
              "maximum_width": maximum_width, "candidate_cap": candidate_cap,
              "status": status, "frontier": frontier, "layers": layers}
    if status == "empty_recurrent_core":
        required_middle_width = 2 * layers[-1]["width"]
        initial_returns = (required_middle_width + 15) // 16
        bound = 0
        for layer in reversed(layers):
            layer["deeper_path_bound"] = bound
            bound, distances = condensation_bound(layer, bound)
            layer["supported_path_bound"] = bound
            layer["condensation_weighted_distances"] = distances
        result["uniform_bound"] = {
            "required_middle_width": required_middle_width,
            "initial_returns_for_disjointness": initial_returns,
            "rank_product": bound_product,
            "coarse_rank_product_bound": bound_product - 1,
            "maximum_returns_after_disjointness": bound,
            "maximum_consecutive_prescribed_returns": initial_returns + bound,
        }
    return result
