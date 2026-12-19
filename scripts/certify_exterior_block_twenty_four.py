"""Record an exact, explicitly capped period-24/growth-10 block frontier."""

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.exterior_growth_lift import (
    base_six_period_twenty_four_profile, constant_bulk_closure, pack_graph,
    period_twenty_four_endpoint_structure,
)


def main():
    def report(row):
        print(json.dumps({key: row[key] for key in
                         ("width", "candidate_states", "candidate_edges", "retained_states", "retained_edges")}),
              flush=True)
    result = base_six_period_twenty_four_profile(33, progress=report)
    closures = [constant_bulk_closure(row) for row in result["graphs"]]
    assert all(row["retained_edges"] == 0 for row in closures)
    assert result["stop"] == {"requested_width": 33,
                              "reason": "candidate states 310140 exceed cap 300000"}
    output = {
        "status": "exact_period_24_growth_10_frontier_with_common_boundary_width_32_exclusion",
        "base": 6, "period": 24, "growth": 10, "upper_potential_slack": 4,
        "endpoint_defect_structure": period_twenty_four_endpoint_structure(result["graphs"][0]),
        "graphs": [pack_graph(row) for row in result["graphs"]],
        "constant_bulk_closure": closures, "caps": result["caps"], "stop": result["stop"],
        "maximum_certified_common_boundary_width": 32,
        "boundary_width_quantifier": "both boundaries in every phase fit the stated common width",
        "arbitrary_boundary_width_decided": False,
        "proof_document": "docs/exterior-block-period-twenty-four.md",
        "limitations": ["Nonempty exterior graphs are necessary conditions, not reverse-add families.",
                        "The width cap is computational, not a mathematical boundary-width bound.",
                        "No all-width insertion induction or new Lychrel number is claimed."]}
    target = ROOT/"results/exterior_block_twenty_four_frontier.json"
    target.write_text(json.dumps(output, separators=(",", ":"))+"\n", encoding="utf-8")
    print(json.dumps({"output": str(target), "status": output["status"], "stop": output["stop"]}))


if __name__ == "__main__":
    main()
