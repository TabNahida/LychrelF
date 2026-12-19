"""Exact recurrent product graphs for the binary cluster order (1,1,2).

Ordinary gaps are finite-state loops, so all positive lengths are covered.
Prune entire control/state SCCs between lifts, including gap interiors.
Pure A-loop components are not recurring cluster sequences.
"""

from time import monotonic

from .binary_overflow_schedule import component_certificate
from .exterior_block_lift import block_transition


DEFAULT_CAPS = {"candidate_states": 200000, "pair_evaluations": 200000,
                "graph_edges": 1000000, "seconds_per_layer": 10}


class ThreeClusterCapReached(Exception):
    pass


def controls(*, singleton_gaps="positive", minimum_double_gap=1):
    """Return control edges (source, target, A/D bit) and cluster starts."""
    if singleton_gaps not in ("positive", "one"):
        raise ValueError("singleton gaps must be positive or one")
    if type(minimum_double_gap) is not int or minimum_double_gap < 1:
        raise ValueError("minimum double gap must be a positive integer")
    words = ((1,), (1,), (1, 1)+(0,)*(minimum_double_gap-1))
    nodes = [(phase, stage) for phase, word in enumerate(words) for stage in range(len(word)+1)]
    edges = []
    for phase, word in enumerate(words):
        for stage, first in enumerate(word):
            edges.append(((phase, stage), (phase, stage+1), first))
        last = (phase, len(word))
        edges.append((last, ((phase+1) % 3, 0), 0))
        if phase == 2 or singleton_gaps == "positive":
            edges.append((last, last, 0))
    return nodes, sorted(edges)


def bounded_three_cluster_lifts(*, maximum_width=40, singleton_gaps="positive",
                                minimum_double_gap=1, caps=None):
    """Keep every finite-gap cluster cycle, without a temporal period filter."""
    if type(maximum_width) is not int or maximum_width < 3:
        raise ValueError("maximum width must be an integer at least three")
    limits = dict(DEFAULT_CAPS)
    if caps:
        if set(caps)-set(limits):
            raise ValueError("unknown cap")
        limits.update(caps)
    if any(type(value) not in (int, float) or value <= 0 for value in limits.values()):
        raise ValueError("caps must be positive")
    control_nodes, control_edges = controls(singleton_gaps=singleton_gaps,
                                            minimum_double_gap=minimum_double_gap)
    outgoing = {node: [] for node in control_nodes}
    for source, target, first in control_edges:
        outgoing[source].append((target, first))
    layers, previous, previous_edges = [], [], set()
    status, frontier = "nonempty_at_width_limit", None
    for width in range(3, maximum_width+1):
        started = monotonic()
        if width == 3:
            states = [(phase, stage, x, y) for phase, stage in control_nodes
                      for x in range(0, 8, 2) for y in range(4, 8)]
        else:
            states = sorted((phase, stage, x+a*(1 << (width-1)), 2*y+z)
                            for phase, stage, x, y in previous for a in (0, 1) for z in (0, 1))
        table, edges = {}, []

        def check_time():
            if monotonic()-started > limits["seconds_per_layer"]:
                raise ThreeClusterCapReached("seconds_per_layer")

        def pair(state, first):
            check_time()
            key = (*state, first)
            if key in table:
                return table[key]
            if len(table) >= limits["pair_evaluations"]:
                raise ThreeClusterCapReached("pair_evaluations")
            targets = set()
            for h0 in (0, 1):
                _, middle, d0, _ = block_transition(2, width, state, h0)
                if d0 != first:
                    continue
                for h1 in (0, 1):
                    _, target, d1, _ = block_transition(2, width, middle, h1)
                    if d1 == 1:
                        targets.add(target)
            table[key] = tuple(sorted(targets))
            return table[key]

        try:
            if len(states) > limits["candidate_states"]:
                raise ThreeClusterCapReached("candidate_states")
            index = {state: i for i, state in enumerate(states)}
            modulus = 1 << (width-1)
            for source, (phase, stage, x, y) in enumerate(states):
                for (next_phase, next_stage), first in outgoing[phase, stage]:
                    for tx, ty in pair((x, y), first):
                        target_state = (next_phase, next_stage, tx, ty)
                        target = index.get(target_state)
                        if target is None:
                            continue
                        if width > 3:
                            projected = ((phase, stage, x % modulus, y//2),
                                         (next_phase, next_stage, tx % modulus, ty//2), first)
                            if projected not in previous_edges:
                                continue
                        if len(edges) >= limits["graph_edges"]:
                            raise ThreeClusterCapReached("graph_edges")
                        edges.append((source, target, first))
            edges.sort()
            check_time()
            components, ranks, cyclic, _ = component_certificate(len(states), edges)
            membership = {v: c for c, component in enumerate(components) for v in component}
            boundary_components = {membership[v] for v in cyclic if states[v][1] == 0}
            retained = sorted(v for c in boundary_components for v in components[c])
            retained_set = set(retained)
            kept_edges = [edge for edge in edges if edge[0] in retained_set
                          and membership[edge[0]] == membership[edge[1]]]
            check_time()
            statistics = {"candidate_states": len(states), "graph_edges": len(edges),
                          "pair_evaluations": len(table), "retained_states": len(retained),
                          "retained_boundary_states": sum(states[v][1] == 0 for v in retained),
                          "recurrent_cluster_components": len(boundary_components),
                          "pure_gap_cyclic_states_discarded": len(set(cyclic)-retained_set)}
            layers.append({"width": width, "states": states,
                           "pair_table": [[*key, list(targets)] for key, targets in sorted(table.items())],
                           "edges": edges, "components": components, "component_ranks": ranks,
                           "retained_indices": retained, "statistics": statistics})
            previous = [states[v] for v in retained]
            previous_edges = {(states[s], states[t], first) for s, t, first in kept_edges}
            if not previous:
                status = "empty_recurrent_cluster_core"
                break
        except ThreeClusterCapReached as error:
            status = "cap_incomplete"
            frontier = {"width": width, "cap": str(error), "candidate_states": len(states),
                        "pair_evaluations_completed": len(table), "graph_edges_so_far": len(edges),
                        "elapsed_seconds": monotonic()-started}
            break
    if status == "nonempty_at_width_limit":
        frontier = {"width": maximum_width+1, "candidate_states": 4*len(previous)}
    return {"cluster_order": [1, 1, 2], "singleton_gaps": singleton_gaps,
            "minimum_double_gap": minimum_double_gap,
            "control_nodes": control_nodes, "control_edges": control_edges,
            "maximum_width": maximum_width, "caps": limits,
            "status": status, "unexpanded_frontier": frontier, "layers": layers,
            "cap_semantics": "Checks inside pair evaluation and edge insertion and before/after SCC processing. Incomplete layers are discarded.",
            "gap_semantics": "Positive finite gap lengths are represented by arbitrary finite paths through ordinary-pair loops. Pure-gap SCCs without cluster starts are discarded."}
