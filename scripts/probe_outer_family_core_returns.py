"""Reproduce the all-core-width test at exactly bases 92, 380, and 1532.

These are indices m=3,4,5 of b_m=3*2**(2*m-1)-4. No conclusion is
extrapolated to other indices. The tested return is exactly
F_(ell+1)(F_ell(W))=(b-1) W 0, not every possible core cycle.
"""

import argparse
from collections import deque
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.core_return_automaton import analyze_base
from scripts.validate_core_return_automaton import (
    independent_edges, initial_states, odd_center,
)


CHECKED_INDICES = (3, 4, 5)


def independently_validate(row):
    """Rebuild all reachable edges by the independent carry enumeration."""
    base = row["base"]
    initial = initial_states(base)
    assert initial == set(map(tuple, row["initial_states"]))
    states = {tuple(item["state"]): item for item in row["states"]}
    assert len(states) == len(row["states"]) == row["reachable_state_count"]
    graph = {}
    for key, item in states.items():
        expected = independent_edges(base, key)
        recorded = {(tuple(edge["target"]), edge["low_w_digit"], edge["high_w_digit"],
                     edge["even_center_accepting"]) for edge in item["edges"]}
        assert expected == recorded
        assert len(recorded) == len(item["edges"])
        assert item["odd_center_accepting"] == odd_center(base, key)
        assert all(edge[0] in states for edge in expected)
        graph[key] = expected
    reached = set(initial)
    queue = deque(initial)
    while queue:
        for target, _, _, _ in graph[queue.popleft()]:
            if target not in reached:
                reached.add(target)
                queue.append(target)
    assert reached == set(states)
    accepting = {key for key, edges in graph.items()
                 if odd_center(base, key) or any(edge[3] for edge in edges)}
    useful = set(accepting)
    while True:
        expanded = useful | {key for key, edges in graph.items()
                             if any(edge[0] in useful for edge in edges)}
        if expanded == useful:
            break
        useful = expanded
    assert useful == {key for key, item in states.items() if item["can_reach_acceptance"]}
    assert len(useful) == row["coaccessible_state_count"]
    assert sum(len(edges) for edges in graph.values()) == row["edge_count"]
    assert sum(odd_center(base, key) for key in states) == row["odd_center_accepting_state_count"]
    assert sum(edge[3] for edges in graph.values() for edge in edges) == row["even_center_accepting_edge_count"]
    assert not accepting and row["status"] == "no_four_step_core_return_at_any_width"
    assert not row["representative_accepting_witnesses"]
    return {"base": base, "initial_state_set_reconstructed": True,
            "transition_sets_reconstructed_by_256_carry_assignments": len(states),
            "reachable_graph_reconstructed": True,
            "coaccessible_graph_reconstructed": True,
            "accepting_state_or_edge_found": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=ROOT / "results/core_return_outer_infinite_family.json")
    args = parser.parse_args()
    bases = [3 * 2**(2*m-1) - 4 for m in CHECKED_INDICES]
    rows = [analyze_base(base) for base in bases]
    validation = [independently_validate(row) for row in rows]
    report = {
        "experiment": "core_return_for_additional_outer_family_bases",
        "bases": bases,
        "family_formula": "b_m=3*2**(2*m-1)-4",
        "family_indices_checked": list(CHECKED_INDICES),
        "all_family_indices_checked": False,
        "extrapolation_to_other_family_members": False,
        "core_width_bound": None,
        "rows": rows,
        "scope": "the exact two-core-map return only; no longer-cycle exclusion",
        "proof_document": "docs/selected-outer-family-core-returns.md",
        "reproduction_command": "python3 scripts/probe_outer_family_core_returns.py",
        "independent_validation": validation,
        "limitations": [
            "Only the three listed bases were checked; the infinite base family is not classified.",
            "The all-width conclusion is supplied by the complete finite folded graph, not a core-width scan.",
            "Other core return periods or transformations remain possible.",
            "No Lychrel nonexistence statement follows from this restricted core obstruction.",
        ],
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"output": str(args.output), "bases_checked": bases,
                      "core_width_bound": None,
                      "reachable_states": [row["reachable_state_count"] for row in rows],
                      "accepting_states_or_edges": [0] * len(rows),
                      "independent_transition_sets_checked": sum(
                          row["transition_sets_reconstructed_by_256_carry_assignments"] for row in validation),
                      "extrapolation_to_other_family_members": False}, indent=2))


if __name__ == "__main__":
    main()
