"""Build capped systematic exterior/bulk graphs and exact interface certificates."""

import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.periodic_boundary_blocks import (
    BoundaryGraphCap, acyclic_interface_ranks, compatible_interface_edges,
    initial_joint_graph, lift_joint_graph,
)


def main():
    source = ROOT/"results/periodic_bulk_analysis.json"
    data = json.loads(source.read_text())
    profiles = []
    for bulk in data["three_digit_graphs"]:
        graph = initial_joint_graph(bulk["base"], bulk["recurrent_edges"])
        graphs = []
        stop = None
        for width in range(1, 9):
            interface = compatible_interface_edges(graph)
            ranks = acyclic_interface_ranks(graph)
            assert ranks is not None
            states = graph["states"]
            indexes = {state: i for i, state in enumerate(states)}
            bulk_words = sorted({state[0] for state in states})
            bulk_indexes = {word: i for i, word in enumerate(bulk_words)}
            row = {"width": width, "candidate_states": graph["candidate_states"],
                   "retained_states": len(states), "retained_edges": len(graph["edges"]),
                   "bulk_words": bulk_words,
                   "states": [[bulk_indexes[bulk], x, y] for bulk, x, y in states],
                   "edges": [[indexes[s], indexes[t], delta, *label] for s, t, delta, label in graph["edges"]],
                   "compatible_interface_edges": len(interface),
                   "interface_ranks": [[indexes[state], rank] for state, rank in sorted(ranks.items())],
                   "maximum_interface_rank": max(ranks.values(), default=0)}
            graphs.append(row)
            print(json.dumps({"base": graph["base"], **{key: row[key] for key in (
                "width", "retained_states", "retained_edges", "compatible_interface_edges", "maximum_interface_rank")}}), flush=True)
            if width == 8:
                stop = {"kind": "requested_width_limit", "completed_width": width}
                break
            try:
                graph = lift_joint_graph(graph, max_candidates=300000)
            except BoundaryGraphCap as error:
                stop = {"kind": "candidate_state_cap", "requested_width": width+1, "reason": str(error)}
                break
        profiles.append({"base": bulk["base"], "graphs": graphs, "stop": stop,
                         "common_boundary_width_excluded": len(graphs)})
    record = {
        "status": "bounded_boundary_exclusion_for_nonconstant_period_three_outer_interiors",
        "proof_document": "docs/periodic-boundary-synthesis.md",
        "bulk_source_sha256": sha256(source.read_bytes()).hexdigest(),
        "caps": {"requested_maximum_width": 8, "maximum_candidate_states": 300000},
        "profiles": profiles, "center_search_started": False,
        "center_search_reason": "Every completed exact exterior interface graph is acyclic.",
        "temporal_period_bound": None, "intervening_word_width_bound": None,
        "scope": "Both outermost paired periodic regions have periods dividing three, at least one is nonconstant, and every recurring phase has both exterior boundaries within the common width. Arbitrary boundary widths remain undecided."}
    target = ROOT/"results/periodic_boundary_synthesis.json.gz"
    with gzip.open(target, "wt", encoding="utf-8") as stream:
        json.dump(record, stream, separators=(",", ":"))
        stream.write("\n")
    print(json.dumps({"output": str(target), "status": record["status"],
                      "frontiers": [(p["base"], p["common_boundary_width_excluded"]) for p in profiles]}))


if __name__ == "__main__":
    main()
