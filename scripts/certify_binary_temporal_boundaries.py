"""Generate complete fixed-temporal radial graphs and acyclicity proofs."""

from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_temporal_boundary import complete_radial_graph, overflow_necklaces


def main():
    cases = [complete_radial_graph(word)
             for period, growth in ((8, 6), (10, 6))
             for word in overflow_necklaces(period, growth)]
    assert all(row["acyclic"] for row in cases)
    positive = complete_radial_graph((0, 1, 0, 1))
    assert not positive["acyclic"]
    data = {
        "status": "complete_fixed_temporal_radial_exclusions",
        "scope": "All stabilized binary outer tails at (period,growth)=(8,6),(10,6); arbitrary exterior width, interior word period, and center.",
        "mask_convention": "Bit t denotes temporal phase t; displayed overflow lists are in increasing temporal order.",
        "requested_cases": [[8, 6], [10, 6]],
        "cases": cases, "positive_control": positive,
        "sources_sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                           for path in (Path(__file__), ROOT/"lychrelf/binary_temporal_boundary.py")},
        "caps": {"maximum_reachable_states_per_graph": 100000,
                 "radial_width_cap": None, "all_requested_graphs_closed": True}
    }
    path = ROOT/"results/binary_temporal_boundaries.json"
    path.write_text(json.dumps(data, indent=2)+"\n")
    print(json.dumps([{key: row[key] for key in
                      ("period", "growth", "overflow", "reachable_states", "reachable_edges",
                       "maximum_matching_outer_width")} for row in cases]))


if __name__ == "__main__":
    main()
