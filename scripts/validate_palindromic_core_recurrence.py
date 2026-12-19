"""Check the compact palindrome recurrence against all 256 carry choices.

Small-base comparisons cover all admissible states, not just reachable
ones. Selected complete numeric graphs give additional all-width audits;
they are not a classification over all bases.
"""

from collections import Counter, deque
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import time

from core_return_automaton import initial_states
from palindromic_core_recurrence import palindromic_edges
from validate_core_return_automaton import independent_edges, odd_center


def check_state(base, state):
    actual = palindromic_edges(base, state)
    expected = {edge for edge in independent_edges(base, state) if edge[2] == state[0]}
    assert actual == expected, (base, state, actual, expected)
    assert all(edge[0][-2:] == (state[-1], state[-2]) and not edge[3] for edge in actual)
    return actual


def complete_graph(base):
    initial = set(initial_states(base))
    reachable = set(initial)
    queue = deque(initial)
    graph = {}
    while queue:
        state = queue.popleft()
        edges = check_state(base, state)
        graph[state] = edges
        for target, _, _, _ in edges:
            if target not in reachable:
                reachable.add(target)
                queue.append(target)
    assert len(reachable) <= 128 * base * base

    # An independent topological pass checks the observed acyclicity.
    # This is evidence in these fixed bases, not a universal theorem.
    degree = {state: 0 for state in reachable}
    for edges in graph.values():
        for target, _, _, _ in edges:
            degree[target] += 1
    queue = deque(state for state, value in degree.items() if value == 0)
    order = []
    while queue:
        state = queue.popleft()
        order.append(state)
        for target, _, _, _ in graph[state]:
            degree[target] -= 1
            if degree[target] == 0:
                queue.append(target)
    acyclic = len(order) == len(reachable)
    accepted_counts = None
    if acyclic:
        path_counts = {state: Counter() for state in reachable}
        for state in initial:
            path_counts[state][0] += 1
        accepted_counts = Counter()
        for state in order:
            for depth, count in path_counts[state].items():
                if odd_center(base, state):
                    accepted_counts[2 * depth + 1] += count
                for target, _, _, _ in graph[state]:
                    path_counts[target][depth + 1] += count
        accepted_counts = {str(width): count for width, count in sorted(accepted_counts.items())}
    return {
        "base": base,
        "initial_state_count": len(initial),
        "reachable_state_count": len(reachable),
        "edge_count": sum(len(edges) for edges in graph.values()),
        "outdegree_histogram": dict(sorted(Counter(len(edges) for edges in graph.values()).items())),
        "acyclic": acyclic,
        "accepted_core_counts_by_width_at_all_widths": accepted_counts,
    }


def main():
    begun = time.monotonic()
    small_bases = [2, 4, 6, 8, 10]
    exhaustive_rows = []
    branch_examples = {}
    state_count = edge_count = 0
    for base in small_bases:
        histogram = Counter()
        for p, t in product(range(base), repeat=2):
            for carries in product((0, 1), repeat=6):
                for h in ((1, 0), (0, 1)):
                    state = (p, t) + carries + h
                    edges = check_state(base, state)
                    histogram[len(edges)] += 1
                    state_count += 1
                    edge_count += len(edges)
                    if len(edges) == 2:
                        targets = sorted(edge[0] for edge in edges)
                        key = "c_left_boundary" if targets[0][2] != targets[1][2] else "d_right_ordinary"
                        branch_examples.setdefault(key, {"base": base, "state": state, "edges": sorted(edges)})
        exhaustive_rows.append({"base": base, "state_count": sum(histogram.values()),
                                "outdegree_histogram": dict(sorted(histogram.items()))})
    assert state_count == 128 * sum(base * base for base in small_bases)
    assert set(branch_examples) == {"c_left_boundary", "d_right_ordinary"}

    samples = sorted(set(range(2, 199, 4)) | {482, 1286, 34706})
    graph_rows = [complete_graph(base) for base in samples]
    collision_path = [
        (1, 0, 1, 0, 0, 0, 1, 1, 1, 0),
        (0, 1, 1, 0, 0, 0, 1, 1, 0, 1),
        (1, 1, 1, 0, 0, 0, 1, 1, 1, 0),
    ]
    assert collision_path[0] in set(initial_states(2))
    for source, target in zip(collision_path, collision_path[1:]):
        assert target in {edge[0] for edge in check_state(2, source)}
    assert collision_path[0][2:] == collision_path[-1][2:]
    collision_degrees = [len(check_state(2, state)) for state in collision_path]
    assert collision_degrees[0] == 1 and collision_degrees[-1] == 0
    result = {
        "status": "compact_palindromic_recurrence_independently_validated",
        "implementation_sha256": sha256(Path(__file__).with_name("palindromic_core_recurrence.py").read_bytes()).hexdigest(),
        "proof_document": "docs/palindromic-core-recurrence.md",
        "theorem_scope": "At most two exact palindromic inward successors in every even base, at arbitrary width, for every admissible folded state with unequal h carries.",
        "exhaustive_small_bases": small_bases,
        "arbitrary_admissible_state_checks": state_count,
        "matching_palindromic_edges": edge_count,
        "exhaustive_state_rows": exhaustive_rows,
        "two_successor_examples": branch_examples,
        "selected_complete_graphs": graph_rows,
        "complete_graph_state_checks": sum(row["reachable_state_count"] for row in graph_rows),
        "all_selected_graphs_acyclic": all(row["acyclic"] for row in graph_rows),
        "carry_only_quotient_counterexample": {
            "base": 2, "reachable_state_path": collision_path,
            "successor_counts": collision_degrees,
            "reason": "The first and last states have identical eight carry bits but disagree on successor existence; omitting p and t is not an exact state quotient.",
        },
        "elapsed_seconds": round(time.monotonic() - begun, 6),
        "limitations": [
            "A two-successor bound alone does not imply bounded path length or any universal accepting-base classification.",
            "Complete graph counts and observed acyclicity concern only the explicitly listed bases.",
            "The accepted objects are exact-return cores; outer shells and nonpalindromicity of full trajectories require separate proofs.",
        ],
        "new_lychrel_base_claimed": False,
        "novelty_claimed": False,
    }
    output = Path("results/palindromic_core_recurrence_validation.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: value for key, value in result.items()
                      if key not in ("exhaustive_state_rows", "two_successor_examples", "selected_complete_graphs")}))


if __name__ == "__main__":
    main()
