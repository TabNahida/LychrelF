"""Extract arbitrary-boundary exclusions from short unrestricted exterior blocks."""

import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.periodic_local_obstructions import (
    alternating_exterior_graph, exterior_layers, increasing_ranks,
    positive_bulk_components, product_edges,
)
from lychrelf.periodic_boundary_blocks import freeze


def main():
    bulk_path = ROOT/"results/periodic_bulk_analysis.json"
    boundary_path = ROOT/"results/periodic_boundary_synthesis.json.gz"
    bulk_data = json.loads(bulk_path.read_text())
    with gzip.open(boundary_path, "rt", encoding="utf-8") as stream:
        earlier = {row["base"]: row for row in json.load(stream)["profiles"]}
    profiles = []
    for bulk in bulk_data["three_digit_graphs"]:
        base = bulk["base"]
        components = positive_bulk_components(bulk["recurrent_edges"])
        selected = []
        surviving_by_width = [{freeze(w) for w in layer["bulk_words"]}
                              for layer in earlier[base]["graphs"]]
        for index, component in enumerate(components):
            vertices = set(component["states"])
            first_missing = next((i+1 for i, surviving in enumerate(surviving_by_width)
                                  if not vertices & surviving), None)
            if first_missing is not None:
                selected.append((index, component, first_missing))
        layers = exterior_layers(base, max((width for _, _, width in selected), default=1))
        certificates = []
        for index, component, width in selected:
            exterior = layers[width-1]
            edges = product_edges(component, exterior)
            ranks = increasing_ranks(len(component["states"])*len(exterior["states"]), edges)
            assert ranks is not None
            certificates.append({"component_index": index, "representative": component["states"][0],
                                 "bulk_states": component["states"], "bulk_edges": component["edges"],
                                 "local_width": width, "product_vertices": len(ranks),
                                 "product_edges": len(edges), "ranks": ranks,
                                 "maximum_rank": max(ranks, default=0)})
        profiles.append({"base": base, "positive_nonconstant_components": len(components),
                         "positive_nonconstant_bulk_states": sum(len(c["states"]) for c in components),
                         "exterior_layers": layers, "excluded_components": certificates,
                         "remaining_components": [{"component_index": i, "representative": c["states"][0],
                                                   "bulk_states": len(c["states"])}
                                                  for i, c in enumerate(components)
                                                  if i not in {s[0] for s in selected}]})
        print(json.dumps({"base": base, "excluded_components": len(certificates),
                          "excluded_bulk_states": sum(len(c["bulk_states"]) for c in certificates)}), flush=True)
    alternating = []
    for base, width in ((3, 3), (4, 2)):
        states, edges = alternating_exterior_graph(base, width)
        ranks = increasing_ranks(len(states), edges)
        assert ranks is not None
        alternating.append({"base": base, "local_width": width,
                            "state_indexing": "(phase, low_block, high_block), in ascending lexicographic order",
                            "vertices": len(states), "edges": len(edges), "ranks": ranks,
                            "maximum_alternating_steps": max(ranks)})
    result = {"status": "selected_period_three_bulk_components_excluded_at_arbitrary_boundary_width",
              "proof_document": "docs/periodic-local-obstructions.md",
              "bulk_source_sha256": sha256(bulk_path.read_bytes()).hexdigest(),
              "discovery_source_sha256": sha256(boundary_path.read_bytes()).hexdigest(),
              "profiles": profiles, "alternating_overflow_obstructions": alternating,
              "temporal_period_bound": None, "total_boundary_width_bound": None,
              "middle_width_bound": None,
              "scope": "Only the explicitly listed bulk components are excluded. No bulk-interface filtering is used."}
    target = ROOT/"results/periodic_local_obstructions.json.gz"
    with target.open("wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as zipped:
            zipped.write((json.dumps(result, separators=(",", ":"))+"\n").encode())
    print(json.dumps({"artifact": str(target), "alternating_bounds":
                      [(r["base"], r["maximum_alternating_steps"]) for r in alternating]}))


if __name__ == "__main__":
    main()
