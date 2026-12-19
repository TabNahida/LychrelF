"""Certify every base-six period-twelve pattern using modular and graph proofs.

All graph survivors are regenerated and saved in full; old graph digests
are not used as certificates. The previous state-limited cases are
decided by the digit-sum growth obstruction.
"""

import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.one_run_modular import one_run_growth_congruence
from lychrelf.one_run_periods import one_run_period_graph
from lychrelf.one_run_reverse_periods import reverse_one_run_period_graph


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT/"results/one_run_period_twelve_certificates.json")
    args = parser.parse_args()
    patterns, counts = [], Counter()
    digits = [1, 2, 4, 3]*3
    for overflow in product((0, 1), repeat=12):
        if not any(overflow):
            continue
        congruence = one_run_growth_congruence(6, 1, 12, sum(overflow))
        if congruence["excluded"]:
            row = {"input_overflow_pattern": overflow, "proof_kind": "digit_sum_growth_congruence",
                   "certificate": congruence}
        else:
            graph = one_run_period_graph(6, digits, overflow, max_states=200000)
            assert graph["graph_exhausted"]
            assert graph["status"] == "no_one_run_cycle_for_this_period_and_overflow_pattern"
            row = {"input_overflow_pattern": overflow, "proof_kind": "complete_forward_carry_graph",
                   "certificate": graph}
        counts[row["proof_kind"]] += 1
        patterns.append(row)
    reverse_probes = []
    for overflow in ((0, 1)*6, (1, 0)*6):
        graph = reverse_one_run_period_graph(6, digits, overflow, max_states=10000)
        reverse_probes.append({key: value for key, value in graph.items() if key != "nodes"})
    result = {
        "status": "all_base_six_period_twelve_one_run_patterns_excluded",
        "base": 6, "period": 12, "bulk_digits": digits,
        "nonzero_overflow_patterns": len(patterns), "proof_kind_counts": dict(counts),
        "all_patterns_excluded": True, "graphs_stored_in_full": True,
        "boundary_width_bound": None, "patterns": patterns,
        "reverse_exploration": {
            "used_in_exclusion_proof": False,
            "description": "Both 10,000-state backward probes remain unresolved; the congruence closes these cases.",
            "reports": reverse_probes},
        "proof_document": "docs/one-run-reverse-automaton.md",
        "consequence_with_previously_certified_periods_four_and_eight": {
            "minimum_possible_one_run_period": 16,
            "period_must_be_multiple_of": 4,
            "growth_must_be_multiple_of": 5},
        "limitations": ["This excludes one-constant-run boundary cycles, not general base-six Lychrel numbers.",
                        "No arbitrary-period exclusion or new infinite family is claimed."]}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, separators=(",", ":"))+"\n", encoding="utf-8")
    print(json.dumps({"output": str(args.output), "proof_kind_counts": dict(counts),
                      "total_graph_state_mask_pairs": sum(row["certificate"]["reachable_state_mask_pairs"]
                          for row in patterns if row["proof_kind"] == "complete_forward_carry_graph")}))


if __name__ == "__main__":
    main()
