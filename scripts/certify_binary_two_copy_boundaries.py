"""Complete fixed-temporal quotient certificates for the growth-12 targets."""

import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_temporal_boundary import overflow_necklaces
from lychrelf.binary_temporal_quotient import quotient_graph


def main():
    cases = []
    for period in (16, 18, 20, 22):
        for word in overflow_necklaces(period, 12):
            case = quotient_graph(word, state_cap=1000000, time_cap_seconds=30)
            cases.append(case)
            print(json.dumps({k: v for k, v in case.items() if k not in ("rows", "initial_states")}), flush=True)
    positive = quotient_graph((0, 1, 0, 1), state_cap=1000000, time_cap_seconds=30)
    assert positive["status"] == "complete_cyclic"
    sources = [Path(__file__), ROOT/"lychrelf/binary_temporal_quotient.py",
               ROOT/"lychrelf/binary_temporal_boundary.py"]
    data = {"status": "all_requested_graphs_complete_acyclic" if all(r["status"] == "complete_acyclic" for r in cases)
            else "requested_graphs_with_explicit_unresolved_cases",
            "requested_periods": [16, 18, 20, 22], "requested_growth": 12,
            "proof_document": "docs/binary-two-copy-boundaries.md",
            "row_schema": ["low_carry_mask", "high_carry_mask", "overflow_shift_memory", "longest_depth_or_null", "target_indices_or_null"],
            "graph_edge_semantics": "Distinct canonical target states; digit labels existentially quantified by exact temporal equations.",
            "cases": cases, "positive_control": positive,
            "sources_sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in sources}}
    path = ROOT/"results/binary_two_copy_boundaries.json.gz"
    path.write_bytes(gzip.compress(json.dumps(data, separators=(",", ":")).encode(), mtime=0))
    summary = {"status": data["status"], "source_sha256": sha256(path.read_bytes()).hexdigest(),
               "case_count": len(cases),
               "totals": {key: sum(row[key] for row in cases) for key in
                          ("discovered_states", "expanded_states", "edges", "unexpanded_states")},
               "cases": [{k: v for k, v in row.items() if k not in ("rows", "initial_states")} for row in cases]}
    (ROOT/"results/binary_two_copy_boundary_summary.json").write_text(json.dumps(summary, indent=2)+"\n")
    print(json.dumps(summary["totals"]))


if __name__ == "__main__":
    main()
