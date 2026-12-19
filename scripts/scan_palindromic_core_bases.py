"""Search complete palindromic core graphs before checking outer shells.

The core recurrence is cheap and the exact outer group criterion can be
linear in the base. Testing the latter only for positive core graphs is
an exact ordering optimization for their conjunction.
"""

import argparse
from collections import Counter, deque
import hashlib
import json
from pathlib import Path
import time

from core_return_automaton import odd_center, witness
from palindromic_core_recurrence import palindromic_edges
from probe_outer_bases import arithmetic_criterion


def nonzero_initial_states(base):
    """The three nonzero boundary states, for b = 2 modulo 4."""
    assert base >= 2 and base % 4 == 2
    half, quarter = base // 2, (base + 2) // 4
    return (
        (half, base - 1, 1, 1, 1, 0, 0, 1, 1, 0),
        (quarter, half - 1, 1, 0, 0, 0, 1, 1, 1, 0),
        (quarter, half, 1, 0, 0, 1, 1, 1, 1, 0),
    )


def inspect_base(base, state_limit=10000, retain_graph=False):
    initial = nonzero_initial_states(base)
    parents = {state: None for state in initial}
    depths = {state: 0 for state in initial}
    queue = deque(initial)
    graph, accepted = {}, []
    while queue:
        state = queue.popleft()
        if odd_center(base, state):
            accepted.append(state)
        edges = palindromic_edges(base, state)
        graph[state] = edges
        for target, _, _, _ in sorted(edges):
            if target not in parents:
                parents[target] = state
                depths[target] = depths[state] + 1
                queue.append(target)
                if len(parents) > state_limit:
                    return {"base": base, "complete": False,
                            "discovered_states": len(parents),
                            "expanded_states": len(graph),
                            "stop_reason": "state_limit"}
    result = {
        "base": base, "complete": True, "reachable_states": len(graph),
        "edges": sum(map(len, graph.values())),
        "maximum_shortest_state_depth": max(depths.values()),
        "accepting_states": len(accepted),
    }
    if accepted:
        selected = min(accepted, key=lambda s: (depths[s], s))
        path = [selected]
        while parents[path[-1]] is not None:
            path.append(parents[path[-1]])
        path.reverse()
        half = [state[0] for state in path]
        digits = half + half[-2::-1]
        assert digits == digits[::-1]
        edge_path = [
            {"target": target, "low_w_digit": target[0],
             "high_w_digit": source[0], "even_center_accepting": False}
            for source, target in zip(path, path[1:])
        ]
        result["shortest_core"] = witness(base, digits, path[0], edge_path, False)
        result["outer_criterion"] = arithmetic_criterion(base)
    if retain_graph:
        result["graph"] = graph
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-base", type=int, default=10000000)
    parser.add_argument("--base-step", type=int, default=12, choices=(4, 12))
    parser.add_argument("--state-limit", type=int, default=10000)
    parser.add_argument("--output", type=Path, default=Path("results/palindromic_core_scan_10000000.json"))
    args = parser.parse_args()
    if args.max_base < 2 or args.state_limit < 3:
        parser.error("require maximum base >= 2 and state limit >= 3")

    start = time.monotonic()
    positives, incomplete, records = [], [], []
    total_states = total_edges = completed = 0
    state_histogram, depth_histogram = Counter(), Counter()
    digest = hashlib.sha256()
    block_rows, block = [], {"bases": 0, "states": 0, "edges": 0}
    for base in range(2, args.max_base + 1, args.base_step):
        row = inspect_base(base, args.state_limit)
        if not row["complete"]:
            incomplete.append(row)
            continue
        completed += 1
        total_states += row["reachable_states"]
        total_edges += row["edges"]
        state_histogram[row["reachable_states"]] += 1
        depth_histogram[row["maximum_shortest_state_depth"]] += 1
        digest.update(f"{base},{row['reachable_states']},{row['edges']},{row['maximum_shortest_state_depth']},{row['accepting_states']}\n".encode())
        if not records or row["reachable_states"] > records[-1]["reachable_states"]:
            records.append({k: v for k, v in row.items() if k not in ("shortest_core", "outer_criterion")})
        if row["accepting_states"]:
            positives.append(row)
            print(json.dumps({"base": base, "core_width": row["shortest_core"]["width"],
                              "outer_shell_exists": row["outer_criterion"]["outer_shell_exists"]}), flush=True)
        block["bases"] += 1
        block["states"] += row["reachable_states"]
        block["edges"] += row["edges"]
        if block["bases"] == 10000:
            block["last_base"] = base
            block_rows.append(block)
            block = {"bases": 0, "states": 0, "edges": 0}
    if block["bases"]:
        block["last_base"] = base
        block_rows.append(block)

    result = {
        "status": "complete_finite_base_all_width_palindromic_search" if not incomplete else "partial_finite_base_palindromic_search",
        "proof_document": "docs/palindromic-core-positive-search.md",
        "minimum_base": 2, "maximum_base": args.max_base,
        "base_residue": 2, "base_modulus": args.base_step,
        "core_width_cutoff": None,
        "per_base_state_limit": args.state_limit,
        "complete_base_count": completed,
        "incomplete_bases": incomplete,
        "total_reachable_states": total_states, "total_edges": total_edges,
        "aggregate_rooted_forest_edge_defect": total_edges - total_states + 3 * completed,
        "all_complete_graphs_are_three_disjoint_rooted_trees": total_edges == total_states - 3 * completed,
        "forest_test_justification": "Each complete graph has three distinct source roots and every other state is reachable from them, so edges >= states - 3. Equality in the aggregate forces equality in every graph, hence every non-root has one incoming edge and no reachable cycle or merger exists.",
        "state_count_histogram": dict(sorted(state_histogram.items())),
        "maximum_shortest_depth_histogram": dict(sorted(depth_histogram.items())),
        "successive_state_count_records": records,
        "completed_blocks": block_rows,
        "per_base_summary_sha256": digest.hexdigest(),
        "summary_digest_format": "UTF-8 lines base,states,edges,maximum_shortest_depth,accepting_states followed by newline, in increasing base order; complete bases only.",
        "accepting_bases": [row["base"] for row in positives],
        "outer_compatible_accepting_bases": [row["base"] for row in positives if row["outer_criterion"]["outer_shell_exists"]],
        "positive_graphs": positives,
        "elapsed_seconds": round(time.monotonic() - start, 6),
        "outer_test_order": "Exact core graphs first; arithmetic_criterion only for accepting bases. Reversing these conjunction tests cannot lose a compatible positive.",
        "limitations": [
            "This is a finite-base search of palindromic two-core-map returns, not an unrestricted Lychrel-number search.",
            "No conclusion is drawn for bases beyond the stated bound or outside the stated residue class.",
            "A shortest core and outer criterion are recorded; a full family certificate remains a separate step for any new positive.",
        ],
        "novelty_claimed": False,
    }
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in
                      ("status", "complete_base_count", "total_reachable_states", "accepting_bases",
                       "outer_compatible_accepting_bases", "elapsed_seconds")}))


if __name__ == "__main__":
    main()
