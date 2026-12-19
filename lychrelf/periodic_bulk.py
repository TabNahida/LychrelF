"""Necessary finite dynamics of paired periodic digit interiors.

Both words are indexed by radial depth from their respective outside ends.
The high output rotates by one position when the full numeral overflows.
The middle and finite boundaries are deliberately not solved by this graph.
"""

from itertools import product

from .exterior_block_lift import cyclic_edges
from .exterior_automaton import exterior_edges


def periodic_carry_outputs(base, sums):
    """All periodic low/high outputs and their outside carry bits."""
    sums = tuple(sums)
    if base < 2 or not sums or any(not 0 <= s <= 2*base-2 for s in sums):
        raise ValueError("valid base and a nonempty digit-pair-sum word required")
    forward, backward = [], []
    for initial in (0, 1):
        carry, digits = initial, []
        for pair_sum in sums:
            carry, digit = divmod(pair_sum+carry, base)
            digits.append(digit)
        if carry == initial:
            forward.append((tuple(digits), initial))
        carry, digits = initial, [0]*len(sums)
        for i in range(len(sums)-1, -1, -1):
            carry, digits[i] = divmod(sums[i]+carry, base)
        if carry == initial:
            backward.append((tuple(digits), initial))
    return tuple((low, high, left, right)
                 for low, left in forward for high, right in backward)


def bulk_successors(base, state):
    """Return edges (source,target,overflow,(low_carry,high_carry))."""
    low, high = map(tuple, state)
    if len(low) != len(high) or not low or any(not 0 <= d < base for d in low+high):
        raise ValueError("equal nonempty widths of valid digits required")
    state = low, high
    sums = tuple(a+b for a, b in zip(low, high))
    return tuple((state, (out_low, out_high if overflow == 0
                         else (out_high[-1],)+out_high[:-1]),
                  overflow, (left, right))
                 for out_low, out_high, left, right in periodic_carry_outputs(base, sums)
                 for overflow in (0, 1))


def periodic_bulk_graph(base, width, *, max_states=200_000):
    """Enumerate a complete necessary graph, refusing to exceed a state cap."""
    if base < 2 or width < 1:
        raise ValueError("base >= 2 and width >= 1 required")
    count = base**(2*width)
    if count > max_states:
        raise ValueError(f"complete graph requires {count} states, above {max_states}")
    words = tuple(product(range(base), repeat=width))
    states = tuple(product(words, repeat=2))
    edges, cache = [], {}
    for state in states:
        sums = tuple(a+b for a, b in zip(*state))
        if sums not in cache:
            cache[sums] = periodic_carry_outputs(base, sums)
        for low, high, left, right in cache[sums]:
            for overflow in (0, 1):
                target = low, high if not overflow else (high[-1],)+high[:-1]
                edges.append((state, target, overflow, (left, right)))
    recurrent, kept = cyclic_edges(states, edges)
    return {"base": base, "word_width": width,
            "complete_state_count": len(states), "complete_edge_count": len(edges),
            "recurrent_states": sorted(recurrent), "recurrent_edges": sorted(kept)}


def two_digit_recurrent_states(base):
    """The proved complete recurrent-state set for width two, in every base."""
    if base < 2:
        raise ValueError("base >= 2 required")
    modulus, power_two = base*base-1, 1
    while modulus % 2 == 0:
        modulus //= 2
        power_two *= 2
    zero, maximum = (0, 0), (base-1, base-1)
    result = set(product((zero, maximum), repeat=2))
    for j in range(1, modulus):
        value = j*power_two
        word = value % base, value//base
        result.add((word, word))
    return result


def is_constant_state(state):
    """Each side is constant; their two constant digits may differ."""
    return all(len(set(word)) == 1 for word in state)


def joint_endpoint_bulk_graph(base, bulk_edges):
    """Synchronize bulk and endpoint transitions on the same overflow bit."""
    endpoints = exterior_edges(base)
    edges = [((source, edge["source"]), (target, edge["target"]), overflow,
              (carries, edge["interior_high_carry"]))
             for source, target, overflow, carries in bulk_edges
             for edge in endpoints if edge["overflow"] == overflow]
    states = {state for edge in edges for state in edge[:2]}
    recurrent, retained = cyclic_edges(states, edges)
    return {"complete_state_count": len(states), "complete_edge_count": len(edges),
            "recurrent_states": sorted(recurrent), "recurrent_edges": sorted(retained)}
