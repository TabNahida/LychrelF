"""Classify two-digit bulk cycles and expose three-digit search candidates."""

from collections import deque
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.periodic_bulk import (
    periodic_bulk_graph, two_digit_recurrent_states, is_constant_state,
)


def positive_nonconstant_cycle(graph):
    """Return one exact necessary bulk cycle with positive length growth."""
    outgoing = {}
    for edge in graph["recurrent_edges"]:
        outgoing.setdefault(edge[0], []).append(edge)
    for first in graph["recurrent_edges"]:
        source, target, overflow, _ = first
        if not overflow or is_constant_state(source):
            continue
        parents, pending = {target: None}, deque([target])
        while pending and source not in parents:
            state = pending.popleft()
            for edge in outgoing[state]:
                if edge[1] not in parents:
                    parents[edge[1]] = edge
                    pending.append(edge[1])
        if source in parents:
            path, state = [], source
            while parents[state] is not None:
                edge = parents[state]
                path.append(edge)
                state = edge[0]
            cycle = [first]+path[::-1]
            assert cycle[-1][1] == cycle[0][0]
            return {"period": len(cycle), "length_growth": sum(e[2] for e in cycle),
                    "edges": cycle,
                    "status": "necessary_bulk_cycle_only_boundaries_unsolved"}
    return None


def main():
    short, longer = [], []
    for base in range(2, 17):
        graph = periodic_bulk_graph(base, 2)
        expected = two_digit_recurrent_states(base)
        assert set(graph["recurrent_states"]) == expected
        nonconstant = [s for s in expected if not is_constant_state(s)]
        assert all(not edge[2] for edge in graph["recurrent_edges"]
                   if not is_constant_state(edge[0]))
        row = {"base": base, "complete_states": graph["complete_state_count"],
               "complete_edges": graph["complete_edge_count"],
               "recurrent_states": len(expected), "recurrent_edges": len(graph["recurrent_edges"]),
               "nonconstant_recurrent_states": len(nonconstant),
               "all_nonconstant_recurrent_edges_have_zero_overflow": True,
               "exact_all_base_formula_agrees": True}
        short.append(row)
        print(json.dumps(row), flush=True)
    for base in range(2, 8):
        graph = periodic_bulk_graph(base, 3)
        graph["positive_nonconstant_cycle"] = positive_nonconstant_cycle(graph)
        graph["nonconstant_recurrent_states"] = sum(not is_constant_state(s) for s in graph["recurrent_states"])
        longer.append(graph)
        print(json.dumps({"base": base, "word_width": 3,
                          "recurrent_states": len(graph["recurrent_states"]),
                          "positive_cycle_period": graph["positive_nonconstant_cycle"]["period"]}), flush=True)
    result = {"status": "two_digit_bulk_theorem_checked_and_three_digit_candidates_recorded",
              "two_digit_scope": short, "three_digit_graphs": longer,
              "proof_document": "docs/periodic-bulk-dynamics.md",
              "scope": "Complete necessary bulk graphs in the stated ranges. Positive bulk cycles do not solve fixed boundaries or prove Lychrel behavior."}
    (ROOT/"results/periodic_bulk_analysis.json").write_text(json.dumps(result, separators=(",", ":"))+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
