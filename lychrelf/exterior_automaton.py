"""Finite endpoint constraints on reverse-and-add length growth.

Only the leading and trailing digits are retained. Interior carries are
allowed independently, so closed walks give necessary conditions rather
than full reverse-and-add families.
"""

from collections import defaultdict


def exterior_edges(base):
    """Return every possible endpoint transition and its length increase."""
    if isinstance(base, bool) or not isinstance(base, int) or base < 2:
        raise ValueError("base must be an integer at least two")
    edges = []
    for low in range(base):
        for high in range(1, base):
            total = low+high
            for carry in (0, 1):
                overflow = (total+carry)//base
                leading = 1 if overflow else total+carry
                edges.append({"source": (low, high), "target": (total % base, leading),
                              "interior_high_carry": carry, "overflow": overflow})
    return edges


def exterior_cycle_bound(base, growth_coefficient, period_coefficient):
    """Certify a*g+c*p >= 0 for every closed endpoint walk.

    Integer Bellman-Ford potentials prove the inequality when no negative
    cycle exists. Every edge and its nonnegative reduced cost are saved.
    Failure to find a potential reports no certified bound.
    """
    for coefficient in (growth_coefficient, period_coefficient):
        if isinstance(coefficient, bool) or not isinstance(coefficient, int):
            raise ValueError("bound coefficients must be integers")
    edges = exterior_edges(base)
    states = sorted({edge["source"] for edge in edges})
    potential = {state: 0 for state in states}
    settled = False
    for _ in states:
        changed = False
        for edge in edges:
            source, target = edge["source"], edge["target"]
            candidate = potential[source]+growth_coefficient*edge["overflow"]+period_coefficient
            if potential[target] > candidate:
                potential[target] = candidate
                changed = True
        if not changed:
            settled = True
            break
    result = {"status": "certified_exterior_cycle_bound" if settled else "no_potential_for_requested_bound",
              "base": base, "growth_coefficient": growth_coefficient,
              "period_coefficient": period_coefficient,
              "inequality": "growth_coefficient*g + period_coefficient*p >= 0",
              "state_count": len(states), "edge_count": len(edges),
              "certified": settled,
              "scope": "every closed leading/trailing-digit walk, hence every fixed-boundary return",
              "proof_document": "docs/exterior-growth-bounds.md"}
    if settled:
        result["potentials"] = [{"state": state, "value": potential[state]} for state in states]
        result["edges"] = [dict(edge, reduced_cost=(growth_coefficient*edge["overflow"]
                           +period_coefficient+potential[edge["source"]]-potential[edge["target"]]))
                           for edge in edges]
        assert all(edge["reduced_cost"] >= 0 for edge in result["edges"])
    return result


def exterior_period_growths(base, period):
    """Compute the exact overflow counts permitted by closed endpoint walks."""
    if isinstance(period, bool) or not isinstance(period, int) or period < 1:
        raise ValueError("period must be a positive integer")
    outgoing = defaultdict(list)
    for edge in exterior_edges(base):
        outgoing[edge["source"]].append((edge["target"], edge["overflow"]))
    growths = set()
    for start in outgoing:
        frontier = {(start, 0)}
        for _ in range(period):
            frontier = {(target, growth+overflow) for source, growth in frontier
                        for target, overflow in outgoing[source]}
        growths.update(growth for target, growth in frontier if target == start)
    return sorted(growths)


def exterior_pattern_admits_cycle(base, pattern):
    """Decide whether the specified cyclic overflow word has an endpoint walk."""
    pattern = tuple(pattern)
    if not pattern or any(isinstance(bit, bool) or not isinstance(bit, int) or bit not in (0, 1)
                          for bit in pattern):
        raise ValueError("pattern must contain integer bits and have positive length")
    outgoing = defaultdict(set)
    states = set()
    for edge in exterior_edges(base):
        states.add(edge["source"])
        outgoing[edge["source"], edge["overflow"]].add(edge["target"])
    for start in states:
        frontier = {start}
        for bit in pattern:
            frontier = {target for state in frontier for target in outgoing[state, bit]}
            if not frontier:
                break
        if start in frontier:
            return True
    return False


def bulk_preserving_rotation_representative(pattern, bulk_period):
    """Choose a cyclic representative without changing the bulk-digit alignment."""
    pattern = tuple(pattern)
    if (not pattern or isinstance(bulk_period, bool) or not isinstance(bulk_period, int)
            or bulk_period < 1 or len(pattern) % bulk_period):
        raise ValueError("bulk_period must positively divide the pattern length")
    if any(isinstance(bit, bool) or not isinstance(bit, int) or bit not in (0, 1) for bit in pattern):
        raise ValueError("pattern entries must be integer bits")
    return min(pattern[shift:]+pattern[:shift] for shift in range(0, len(pattern), bulk_period))
