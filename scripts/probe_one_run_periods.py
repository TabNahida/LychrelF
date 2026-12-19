"""Decide specified one-run periods at all finite boundary widths.

Every nonzero overflow pattern is enumerated. A complete negative graph
excludes its exact pattern; a state limit remains unresolved. The optional
period-twelve profile saves compact graph digests and does not relabel its
two unresolved alternating patterns as obstructions.
"""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.one_run_periods import one_run_period_graph


DEFAULT_CASES = [(4, 1, 2), (4, 1, 4), (6, 1, 4), (6, 1, 8),
                 (7, 2, 2), (7, 2, 4), (7, 2, 6),
                 (10, 3, 2), (10, 3, 4), (10, 1, 6), (10, 3, 6),
                 (13, 4, 2), (13, 4, 4), (13, 4, 6)]


def digest(report):
    return sha256(json.dumps(report, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def summarize(report):
    fields = ("status", "input_overflow_pattern", "phase_rotation", "parameter_growth",
              "reachable_state_mask_pairs", "distinct_carry_buffer_states", "expanded_edges",
              "graph_exhausted", "reachable_bulk_mismatch_masks", "boundary_width_bound")
    return {**{field: report[field] for field in fields}, "complete_report_sha256": digest(report)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base-six-period-twelve", action="store_true")
    parser.add_argument("--max-states", type=int, default=200000)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.max_states < 1:
        parser.error("max-states must be positive")
    compact = args.base_six_period_twelve
    cases = [(6, 1, 12)] if compact else DEFAULT_CASES
    target = args.output or ROOT / ("results/one_run_period_twelve_probe.json" if compact
                                    else "results/one_run_period_graphs.json")
    groups = []
    for base, initial_digit, period in cases:
        digits = [initial_digit*pow(2, i, base-1) % (base-1) for i in range(period)]
        rows, counts, state_sum = [], Counter(), 0
        for overflow in product((0, 1), repeat=period):
            if not any(overflow):
                continue  # A positive integer cannot return without growth.
            report = one_run_period_graph(base, digits, overflow, max_states=args.max_states)
            counts[report["status"]] += 1
            state_sum += report["reachable_state_mask_pairs"]
            rows.append(summarize(report) if compact else report)
        group = {"base": base, "initial_bulk_digit": initial_digit, "period": period,
                 "bulk_digits": digits, "nonzero_overflow_patterns": 2**period-1,
                 "status_counts": dict(counts), "reachable_state_mask_pair_sum": state_sum,
                 "all_patterns_excluded": counts["no_one_run_cycle_for_this_period_and_overflow_pattern"] == 2**period-1,
                 "graphs_stored_in_full": not compact, "patterns": rows}
        groups.append(group)
        print(json.dumps({k: v for k, v in group.items() if k != "patterns"}), flush=True)
    result = {"status": "exact_fixed_period_one_run_graph_survey", "boundary_width_bound": None,
              "max_states_per_pattern": args.max_states, "groups": groups,
              "proof_document": "docs/one-run-period-automaton.md",
              "all_periods_classified": False,
              "limitations": ["Only the listed periods and bulk cycles are covered.",
                              "State-limited patterns remain unresolved.",
                              "The result does not classify arbitrary Lychrel trajectories."]}
    if not compact:
        control = one_run_period_graph(4, [2, 1, 2, 1, 2, 1], [0, 1, 1, 0, 0, 1],
                                       max_states=args.max_states)
        assert control["status"] == "verified_one_run_period_family"
        result["known_base_four_positive_control"] = {
            "source": "https://www.mathpages.com/home/dseal.htm", "new_example_claimed": False,
            "report": control}
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(result, separators=(",", ":")) + "\n", encoding="utf-8")
    print(json.dumps({"output": str(target), "group_count": len(groups),
                      "unresolved_patterns": sum(g["status_counts"].get("unresolved_state_limit", 0)
                                                 for g in groups)}))


if __name__ == "__main__":
    main()
