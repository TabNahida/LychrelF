"""Certify the base-six period-twenty one-run obstruction by block induction."""

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.exterior_block_lift import (
    base_six_period_twenty_block_profile, certify_complementary_insertion,
)


def main():
    graphs = base_six_period_twenty_block_profile(14)
    induction = certify_complementary_insertion(graphs[11], graphs[12], graphs[13])
    result = {
        "status": "base_six_period_twenty_one_run_excluded_by_symbolic_block_induction",
        "base": 6, "period": 20, "parameter_growth": 10,
        "reduction_to_growth_ten": {
            "bulk_period_divisor": 4, "modular_growth_divisor": 5,
            "endpoint_growth_interval": ["20/3", "10"], "surviving_growths": [10]},
        "graphs": graphs, "symbolic_insertion_induction": induction,
        "width_three_pattern_reduction": {
            "remaining_cyclic_patterns": ["01 repeated ten times", "10 repeated ten times"],
            "previous_bulk_aligned_patterns": 182, "remaining_bulk_aligned_patterns": 2,
            "full_graph": "graphs[2]"},
        "forced_digit_structure": {
            "for_every_block_width_m_at_least": 14,
            "radial_depths_inclusive": ["6", "m-7"],
            "paired_digits": [[0, 5], [5, 0]],
            "one_constant_bulk_cannot_match_both_ends": True},
        "consequence_with_previously_certified_periods": {
            "minimum_possible_one_run_period": 24, "period_multiple": 4,
            "growth_multiple": 5, "next_period_admissible_growths": [10]},
        "boundary_width_bound": None,
        "proof_document": "docs/exterior-block-period-twenty.md",
        "exploratory_history": {
            "unfiltered_cycle_lifting_width_twelve_states": 55439,
            "period_filtered_counts_stabilized_from_width": 12,
            "finite_size_stabilization_used_as_proof": False,
            "symbolic_induction_replaces_finite_observation": True,
            "forward_radial_graphs_expanded": 0},
        "limitations": ["The exclusion concerns one growing constant-digit run with fixed finite boundaries.",
                        "Complementary growing runs or other bulk languages are not excluded.",
                        "No new Lychrel number or general base-six termination theorem is claimed."]}
    target = ROOT/"results/exterior_block_twenty_certificate.json"
    target.write_text(json.dumps(result, separators=(",", ":"))+"\n", encoding="utf-8")
    print(json.dumps({"output": str(target), "status": result["status"],
                      "block_profile": [(g["width"], g["retained_states"], g["retained_edges"]) for g in graphs],
                      "symbolic_candidate_templates": induction["candidate_templates"],
                      "affine_carry_range_checks": induction["affine_carry_range_checks"]}))


if __name__ == "__main__":
    main()
