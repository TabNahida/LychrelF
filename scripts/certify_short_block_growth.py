"""Save improved local growth intervals and why scalar means miss some SCCs."""

import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.periodic_local_obstructions import exterior_layers, positive_bulk_components
from lychrelf.short_block_growth import (
    closed_witness, complete_exterior_graph, minimum_mean, potential_certificate,
)


def main():
    rows = []
    for base, widths in ((2, (3, 5)), (3, (3, 4)), (4, (2,))):
        layers = exterior_layers(base, max(widths))
        for width in widths:
            layer = layers[width-1]
            lower = minimum_mean(layer["states"], layer["edges"])
            upper = minimum_mean(layer["states"], layer["edges"], -1)
            states, edges = complete_exterior_graph(base, width)
            low = potential_certificate(states, edges, lower.denominator, -lower.numerator)
            high = potential_certificate(states, edges, -upper.denominator, upper.numerator)
            rows.append({"base": base, "local_width": width, "vertices": len(states), "edges": len(edges),
                         "recurrent_vertices": len(layer["states"]), "recurrent_edges": len(layer["edges"]),
                         "lower_mean": str(lower), "upper_mean": str(upper),
                         "state_indexing": "(low_block, high_block), in ascending lexicographic order",
                         "lower_certificate": low, "upper_certificate": high})
            print(json.dumps({"base": base, "width": width, "lower": str(lower), "upper": str(upper),
                              "potential_spans": [low["potential_span"], high["potential_span"]]}), flush=True)
    bulk = json.loads((ROOT/"results/periodic_bulk_analysis.json").read_text())
    failures = []
    for base, index in ((4, 2), (5, 2)):
        profile = next(row for row in bulk["three_digit_graphs"] if row["base"] == base)
        component = positive_bulk_components(profile["recurrent_edges"])[index]
        witnesses = [closed_witness(component["states"], [e for e in component["edges"] if e[2] == delta])
                     for delta in (0, 1)]
        assert all(witnesses)
        failures.append({"base": base, "component_index": index,
                         "representative": component["states"][0],
                         "bulk_mean_interval": ["0", "1"],
                         "zero_overflow_cycle": witnesses[0], "all_overflow_cycle": witnesses[1],
                         "reason": "Bulk mean interval overlaps the exterior interval, while the complete synchronized local product is acyclic."})
    result = {"status": "sharp_short_block_growth_potentials_certified",
              "rows": rows, "failed_scalar_component_tests": failures,
              "proof_document": "docs/periodic-local-obstructions.md",
              "scope": "Sharp for the stated necessary local graphs; actual trajectory attainment is not claimed."}
    target = ROOT/"results/short_block_growth.json.gz"
    with target.open("wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as stream:
            stream.write((json.dumps(result, separators=(",", ":"))+"\n").encode())


if __name__ == "__main__":
    main()
