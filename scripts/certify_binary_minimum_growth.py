"""Generate the uniform binary alternating-boundary classification."""

from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.binary_minimum_growth import (
    TEMPLATE_EDGES, WORD_FORMS, complete_alternating_core,
    template_states, universal_lift_certificate,
)
from lychrelf.periodic_local_obstructions import positive_bulk_components
from lychrelf.short_block_growth import closed_witness


def main():
    base = complete_alternating_core(4)
    ordered = template_states(4)
    assert base["states"] == sorted(ordered)
    assert set(base["edges"]) == {(ordered[s], ordered[t], delta, carry)
                                  for s, t, delta, carry in TEMPLATE_EDGES}
    induction = universal_lift_certificate()
    bulk_data = json.loads((ROOT/"results/periodic_bulk_analysis.json").read_text())
    binary_bulk = next(row for row in bulk_data["three_digit_graphs"] if row["base"] == 2)
    alternating_bulk_cycles = []
    for index, component in enumerate(positive_bulk_components(binary_bulk["recurrent_edges"])):
        vertices = [(state, phase) for state in component["states"] for phase in (0, 1)]
        edges = [((source, delta), (target, 1-delta), delta, carry)
                 for source, target, delta, carry in component["edges"]]
        witness = closed_witness(vertices, edges)
        assert witness is not None
        alternating_bulk_cycles.append({"component_index": index,
                                        "representative": component["states"][0],
                                        "cycle": [(s[0], t[0], delta, carry) for s, t, delta, carry in witness]})
    record = {"status": "binary_minimum_growth_outer_tail_classification_certified",
              "proof_document": "docs/binary-minimum-growth-boundaries.md",
              "sources_sha256": {
                  str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                  for path in (Path(__file__), ROOT/"lychrelf/binary_minimum_growth.py",
                               ROOT/"lychrelf/periodic_local_obstructions.py",
                               ROOT/"lychrelf/short_block_growth.py",
                               ROOT/"results/periodic_bulk_analysis.json")},
              "word_forms": WORD_FORMS, "template_edges": TEMPLATE_EDGES,
              "base_case": base, "universal_induction": induction,
              "surviving_bulk_alternating_cycles": alternating_bulk_cycles,
              "overflow_only_products_cannot_exclude_these_components_at_any_local_width": True,
              "constant_outer_bulk_necessary_at_exact_return_rate": "1/2",
              "exterior_width_bound": None, "temporal_period_bound": None,
              "interior_word_period_bound": None,
              "scope": "Fixed-boundary returning families with stable outer prefixes. Equality is for finite return growth, not merely an asymptotic rate."}
    (ROOT/"results/binary_minimum_growth_boundaries.json").write_text(
        json.dumps(record, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({"status": record["status"], "base_case": [len(base["states"]), len(base["edges"])],
                      "candidate_vertices": len(induction["candidate_coefficients"]),
                      "affine_range_checks": len(induction["range_checks"]),
                      "symbolic_raw_edges": len(induction["raw_edges"]),
                      "two_layer_projection": induction["two_layer_projection"]}))


if __name__ == "__main__":
    main()
