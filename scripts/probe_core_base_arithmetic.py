"""Check arithmetic obstructions and symbolic graph regimes for core returns.

The universal arguments are in docs/core-base-arithmetic.md. The bounded
survey exhausts every reachable state at each listed base, with no core-width
cutoff. Edge enumeration solves carry equations in constant work per state.
"""

import argparse
from collections import deque
import json
from pathlib import Path

from core_return_automaton import initial_states, odd_center
from validate_core_return_automaton import independent_edges


def explicit_initial_states(base):
    middle = (base - 1) // 2
    zero = (0, base - 1, 0, 1, 1, 0, 0, 1, 1, 0)
    half = ((base + 1) // 2, base - 1, 1, 1 - base % 2, 1, 0, 0, 1, 1, 0)
    quarters = {(middle // 2 + 1, middle + bit, 1, middle % 2,
                 0, bit, 1, (base - 1) % 2, 1, 0) for bit in (0, 1)}
    return {zero, half} | quarters


def expected_small_graph(base):
    """The proved four-state odd and eight-state 4|b>=8 graph regimes."""
    starts = explicit_initial_states(base)
    zero = (0, base - 1, 0, 1, 1, 0, 0, 1, 1, 0)
    graph = {state: set() for state in starts}
    graph[zero] = {(state, state[0], base - 1, False) for state in starts}
    if base % 2:
        return graph
    if base % 4 or base < 8:
        return None
    parameter = base // 4
    half = (2 * parameter, base - 1, 1, 1, 1, 0, 0, 1, 1, 0)
    for high_carry in (0, 1):
        for addition_carry in (0, 1):
            low = 5 * parameter // 2 - high_carry
            high = 2 * parameter - 1 + high_carry
            target = (low, parameter - 1 + addition_carry, 1, parameter % 2,
                      0, addition_carry, 1, 1, 0, high_carry)
            graph[target] = set()
            graph[half].add((target, low, high, False))
    return graph


def reverse_width(value, base, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = result * base + digit
    assert value == 0
    return result


def digits_width(value, base, width):
    result = []
    for _ in range(width):
        value, digit = divmod(value, base)
        result.append(digit)
    assert value == 0
    return result[::-1]


def exact_witness(base, terminal, parents, final_edge=None):
    edges = [] if final_edge is None else [final_edge]
    state = terminal
    while parents[state] is not None:
        source, edge = parents[state]
        edges.append(edge)
        state = source
    # The optional last edge was added first, so the entire list reverses once.
    edges.reverse()
    low = [state[0]] + [edge[1] for edge in edges]
    high = [edge[2] for edge in edges]
    if final_edge is not None:
        low.pop()
    word = high + low[::-1]
    value = 0
    for digit in word:
        value = value * base + digit
    original = value
    width = len(word)
    stages = []
    for stage_width in (width, width + 1):
        z = value - base ** stage_width + base * reverse_width(value, base, stage_width) + base - 1
        assert 0 <= z < base ** (stage_width + 1)
        image = z + 1 + reverse_width(z, base, stage_width + 1)
        assert 0 <= image < base ** (stage_width + 1)
        stages.append({"z_digits": digits_width(z, base, stage_width + 1),
                       "image_digits": digits_width(image, base, stage_width + 1)})
        value = image
    assert value == (base - 1) * base ** (width + 1) + base * original
    assert (15 * original - 5) % (base - 1) == 0
    assert (original - (-1) ** width) % (base + 1) == 0
    return {"width": width, "digits_most_first": word, "value": str(original),
            "center": "odd" if final_edge is None else "even",
            "original_core_equations_verified": True, "stages": stages}


def analyze_base(base):
    starts = explicit_initial_states(base)
    assert starts == set(initial_states(base))
    parents = {state: None for state in starts}
    queue = deque((state, 0) for state in sorted(starts))
    graph = {}
    best = None
    odd_count = even_count = 0
    while queue:
        state, depth = queue.popleft()
        if odd_center(base, state):
            odd_count += 1
            candidate = (2 * depth + 1, state, None)
            if best is None or candidate[0] < best[0]:
                best = candidate
        edges = independent_edges(base, state)
        graph[state] = edges
        for edge in sorted(edges):
            target, _, _, even = edge
            if even:
                even_count += 1
                candidate = (2 * depth + 2, state, edge)
                if best is None or candidate[0] < best[0]:
                    best = candidate
            if target not in parents:
                parents[target] = (state, edge)
                queue.append((target, depth + 1))
    expected = expected_small_graph(base)
    if expected is not None:
        assert graph == expected
        assert best is None
    if best is not None:
        assert base % 4 == 2 and base % 3 != 1
    record = {
        "base": base, "core_return_exists": best is not None,
        "reachable_state_count": len(graph),
        "edge_count": sum(map(len, graph.values())),
        "odd_center_accepting_state_count": odd_count,
        "even_center_accepting_edge_count": even_count,
        "symbolic_small_graph_verified": expected is not None,
        "necessary_base_congruence_satisfied": base % 12 in (2, 6),
    }
    if best is not None:
        record["minimum_core_width"] = best[0]
        record["shortest_core"] = exact_witness(base, best[1], parents, best[2])
        assert record["shortest_core"]["width"] == best[0]
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-base", type=int, default=150)
    parser.add_argument("--output", type=Path, default=Path("results/core_base_arithmetic_bases2_150.json"))
    args = parser.parse_args()
    if args.max_base < 2:
        parser.error("maximum base must be at least two")
    rows = [analyze_base(base) for base in range(2, args.max_base + 1)]
    references = json.loads(Path("results/core_return_automata_bases2_36.json").read_text())["rows"]
    compared = 0
    for old, new in zip(references, rows):
        assert old["base"] == new["base"]
        for key in ("reachable_state_count", "edge_count", "odd_center_accepting_state_count",
                    "even_center_accepting_edge_count", "minimum_core_width"):
            assert old.get(key) == new.get(key), (new["base"], key)
        compared += 1
    report = {
        "status": "core_base_obstructions_and_bounded_all_width_survey_verified",
        "proof_document": "docs/core-base-arithmetic.md",
        "maximum_base": args.max_base,
        "core_width_cutoff": None,
        "universal_necessary_base_condition": "b == 2 or 6 modulo 12",
        "condition_claimed_sufficient": False,
        "saved_full_graph_comparisons": compared,
        "symbolic_small_graph_comparisons": sum(row["symbolic_small_graph_verified"] for row in rows),
        "bases_with_core_returns": [row["base"] for row in rows if row["core_return_exists"]],
        "rows": rows,
        "scope": "Exactly two defined core-map applications with target (b-1) W 0; other normalized periods remain separate.",
        "novelty_claimed": False,
    }
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({key: value for key, value in report.items() if key != "rows"}))


if __name__ == "__main__":
    main()
