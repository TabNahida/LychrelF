"""Growth-aware exterior block lifting with explicit finite resource caps.

The upper endpoint potential converts period p, growth g to the small
nonnegative cost budget p-2*g. Pruning preserves exactly all edges on
closed walks with both prescribed length and prescribed growth.
"""

from collections import Counter, defaultdict

from .exterior_automaton import exterior_cycle_bound
from .exterior_block_lift import block_transition, cyclic_edges


class ExplorationCap(RuntimeError):
    """An announced resource cap stopped expansion without proving exclusion."""


def cost_period_edge_core(states, edges, period, budget, edge_cost,
                          *, max_cyclic_states=12000):
    """Retain edges on closed length-period walks of total nonnegative cost.

    Edges may be repeated. Integer bitsets store exact-length reachability
    separately for every cost from zero through the prescribed budget.
    """
    if period < 1 or budget < 0:
        raise ValueError("period must be positive and budget nonnegative")
    costs = {edge: edge_cost(edge) for edge in edges}
    if any(isinstance(cost, bool) or not isinstance(cost, int) or cost < 0
           for cost in costs.values()):
        raise ValueError("every edge cost must be a nonnegative integer")
    states, edges = cyclic_edges(states, [edge for edge in edges if costs[edge] <= budget])
    states = sorted(states)
    if len(states) > max_cyclic_states:
        raise ExplorationCap(f"cyclic states {len(states)} exceed cap {max_cyclic_states}")
    indexes = {state: index for index, state in enumerate(states)}
    outgoing = [[] for _ in states]
    for source, target, delta, carry in edges:
        edge = source, target, delta, carry
        outgoing[indexes[source]].append((indexes[target], costs[edge]))
    reachable = [[0]*len(states) for _ in range(budget+1)]
    reachable[0] = [1 << index for index in range(len(states))]
    for _ in range(period-1):
        following = [[0]*len(states) for _ in range(budget+1)]
        for source, targets in enumerate(outgoing):
            for target, cost in targets:
                for remaining in range(budget-cost+1):
                    following[remaining+cost][source] |= reachable[remaining][target]
        reachable = following
    retained = [edge for edge in edges
                if reachable[budget-costs[edge]][indexes[edge[1]]] >> indexes[edge[0]] & 1]
    return {state for edge in retained for state in edge[:2]}, sorted(retained)


def base_six_upper_potential():
    bound = exterior_cycle_bound(6, -2, 1)
    assert bound["certified"]
    return {tuple(row["state"]): row["value"] for row in bound["potentials"]}


def block_upper_cost(edge, width, potential):
    source, target, overflow, _ = edge
    scale = 6**(width-1)
    project = lambda state: (state[0] % 6, state[1]//scale)
    return 1-2*overflow+potential[project(source)]-potential[project(target)]


def lift_growth_block_graph(width, previous_states, previous_edges, period=24, growth=10,
                            *, max_candidate_states=300000, max_cyclic_states=12000):
    count = 36*len(previous_states)
    if count > max_candidate_states:
        raise ExplorationCap(f"candidate states {count} exceed cap {max_candidate_states}")
    old_modulus = 6**(width-1)
    candidates = {(x+u*old_modulus, 6*y+v)
                  for x, y in previous_states for u in range(6) for v in range(6)}
    previous_edges = set(previous_edges)
    potential = base_six_upper_potential()
    edges = []
    for state in sorted(candidates):
        low, high = state
        for carry in (0, 1):
            edge = block_transition(6, width, state, carry)
            _, target, overflow, _ = edge
            if target not in candidates:
                continue
            old_source = low % old_modulus, high//6
            old_target = target[0] % old_modulus, target[1]//6
            old_carry = (low//old_modulus+high % 6+carry)//6
            if (old_source, old_target, overflow, old_carry) in previous_edges:
                edges.append(edge)
    states, retained = cost_period_edge_core(
        candidates, edges, period, period-2*growth,
        lambda edge: block_upper_cost(edge, width, potential),
        max_cyclic_states=max_cyclic_states)
    return {"width": width, "candidate_states": len(candidates), "candidate_edges": len(edges),
            "states": sorted(states), "edges": retained,
            "retained_states": len(states), "retained_edges": len(retained)}


def base_six_period_twenty_four_profile(max_width=14, *, max_candidate_states=300000,
                                      max_cyclic_states=12000, progress=None):
    bound = exterior_cycle_bound(6, -2, 1)
    edges = [(row["source"], row["target"], row["overflow"], row["interior_high_carry"])
             for row in bound["edges"]]
    potential = base_six_upper_potential()
    states = {edge[0] for edge in edges}
    states, edges = cost_period_edge_core(states, edges, 24, 4,
                                        lambda edge: block_upper_cost(edge, 1, potential),
                                        max_cyclic_states=max_cyclic_states)
    rows = [{"width": 1, "candidate_states": 30, "candidate_edges": 60,
             "states": sorted(states), "edges": edges,
             "retained_states": len(states), "retained_edges": len(edges)}]
    if progress:
        progress(rows[0])
    stop = None
    for width in range(2, max_width+1):
        try:
            row = lift_growth_block_graph(width, states, edges,
                                          max_candidate_states=max_candidate_states,
                                          max_cyclic_states=max_cyclic_states)
        except ExplorationCap as error:
            stop = {"requested_width": width, "reason": str(error)}
            break
        rows.append(row)
        states, edges = set(row["states"]), row["edges"]
        if progress:
            progress(row)
        if not states:
            break
    return {"graphs": rows, "stop": stop,
            "caps": {"max_width": max_width, "max_candidate_states": max_candidate_states,
                     "max_cyclic_states": max_cyclic_states}}


def constant_bulk_edges(graph):
    """Exact transitions for equally wide boundaries around a uniform bulk.

    The expanded vertex is (exterior_state, phase). The phase specifies
    the bulk digit in the orbit (1,2,4,3), and advances at every step.
    """
    width, modulus = graph["width"], 6**graph["width"]
    from .exterior_block_lift import reverse_fixed
    edges = []
    for source, target, overflow, carry in graph["edges"]:
        bottom = source[0]+reverse_fixed(source[1], 6, width)
        top = source[1]+reverse_fixed(source[0], 6, width)+carry
        for phase, digit in enumerate((1, 2, 4, 3)):
            bulk_carry = 2*digit//6
            next_digit = 2*digit-5*bulk_carry
            if bottom//modulus != bulk_carry or carry != bulk_carry:
                continue
            if overflow and top % 6 != next_digit:
                continue
            edges.append(((source, phase), (target, (phase+1) % 4), overflow, carry))
    return edges


def constant_bulk_closure(graph, *, max_cyclic_states=12000):
    edges = constant_bulk_edges(graph)
    potential = base_six_upper_potential()
    states = {state for edge in edges for state in edge[:2]}
    def cost(edge):
        source, target, overflow, carry = edge
        return block_upper_cost((source[0], target[0], overflow, carry), graph["width"], potential)
    retained, retained_edges = cost_period_edge_core(
        states, edges, 24, 4, cost, max_cyclic_states=max_cyclic_states)
    return {"width": graph["width"], "compatible_edges": len(edges),
            "retained_states": len(retained), "retained_edges": len(retained_edges)}


def pack_graph(graph):
    """Use vertex indexes to keep the fully reproducible certificate compact."""
    ordered = list(graph["states"])
    indexes = {state: index for index, state in enumerate(ordered)}
    return dict(graph, edges=[[indexes[s], indexes[t], d, h] for s, t, d, h in graph["edges"]],
                edge_encoding="state indexes, overflow, interior high carry")


def unpack_graph(graph):
    states = list(map(tuple, graph["states"]))
    return dict(graph, states=states,
                edges=[(states[s], states[t], d, h) for s, t, d, h in graph["edges"]])


def period_twenty_four_endpoint_structure(graph):
    """Count labelled rooted walks and expose their four unit-cost defects."""
    assert graph["width"] == 1
    potential = base_six_upper_potential()
    costs = {edge: block_upper_cost(edge, 1, potential) for edge in graph["edges"]}
    outgoing = defaultdict(list)
    for edge, cost in costs.items():
        outgoing[edge[0]].append((edge[1], cost))
    counts = Counter()
    for start in graph["states"]:
        frontier = {(start, 0, 0): 1}
        for _ in range(24):
            following = defaultdict(int)
            for (state, cost, positive), count in frontier.items():
                for target, increment in outgoing[state]:
                    if cost+increment <= 4:
                        following[target, cost+increment, positive+bool(increment)] += count
            frontier = following
        for (state, cost, positive), count in frontier.items():
            if state == start and cost == 4:
                counts[positive] += count
    return {"retained_costs": sorted(set(costs.values())),
            "unit_cost_edges": [edge for edge, cost in costs.items() if cost == 1],
            "zero_cost_edge_count": sum(cost == 0 for cost in costs.values()),
            "rooted_labelled_walks_by_positive_edge_count":
                [{"positive_edges": positive, "walks": count} for positive, count in sorted(counts.items())],
            "walk_count_convention": "starting vertex and all 24 carry-labelled edges are distinguished"}
