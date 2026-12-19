"""Save explicit endpoint potentials and the base-six period-sixteen exclusion."""

from collections import Counter
from itertools import combinations
import json
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.exterior_automaton import (
    bulk_preserving_rotation_representative, exterior_cycle_bound,
    exterior_pattern_admits_cycle, exterior_period_growths,
)


def main():
    bounds = [exterior_cycle_bound(6, 3, -1), exterior_cycle_bound(6, -2, 1)]
    assert all(bound["certified"] for bound in bounds)
    groups = []
    for growth in (5, 10, 15):
        orbits = Counter()
        for indices in combinations(range(16), growth):
            pattern = tuple(int(i in indices) for i in range(16))
            orbits[bulk_preserving_rotation_representative(pattern, 4)] += 1
        assert all(not exterior_pattern_admits_cycle(6, pattern) for pattern in orbits)
        groups.append({"growth": growth, "original_pattern_count": comb(16, growth),
                       "representative_count": len(orbits),
                       "orbit_size_counts": dict(Counter(orbits.values())),
                       "all_endpoint_languages_empty": True,
                       "representative_patterns": [list(pattern) for pattern in sorted(orbits)]})
    period_twenty_orbits = Counter()
    for indices in combinations(range(20), 10):
        pattern = tuple(int(i in indices) for i in range(20))
        period_twenty_orbits[bulk_preserving_rotation_representative(pattern, 4)] += 1
    period_twenty_survivors = [pattern for pattern in sorted(period_twenty_orbits)
                              if exterior_pattern_admits_cycle(6, pattern)]
    result = {
        "status": "base_six_endpoint_growth_bounds_and_period_sixteen_exclusion_certified",
        "base": 6, "endpoint_cycle_bounds": bounds,
        "tight_endpoint_walks": [
            {"period": 3, "growth": 1,
             "states": [[0, 1], [1, 2], [3, 3], [0, 1]], "interior_high_carries": [1, 0, 0]},
            {"period": 2, "growth": 1,
             "states": [[3, 1], [4, 5], [3, 1]], "interior_high_carries": [1, 0]}],
        "period_sixteen": {
            "nonzero_overflow_patterns": 2**16-1,
            "modular_required_growth_multiple": 5,
            "modular_admissible_growths": [5, 10, 15],
            "modular_excluded_pattern_count": 2**16-1-sum(comb(16, g) for g in (5, 10, 15)),
            "endpoint_possible_growths": exterior_period_growths(6, 16),
            "modular_and_endpoint_growth_intersection": [],
            "groups": groups, "all_patterns_excluded": True,
            "forward_carry_graph_expansions_needed": 0},
        "next_period_twenty": {
            "endpoint_possible_growths": exterior_period_growths(6, 20),
            "combined_admissible_growths": [10], "existence_decided": False,
            "modular_and_mean_bound_surviving_patterns": comb(20, 10),
            "rotation_representatives_scanned": len(period_twenty_orbits),
            "endpoint_surviving_representative_count": len(period_twenty_survivors),
            "endpoint_surviving_original_pattern_count": sum(period_twenty_orbits[p] for p in period_twenty_survivors),
            "endpoint_surviving_representatives": [list(p) for p in period_twenty_survivors],
            "full_interior_carry_graphs_decided": False},
        "consequence_with_previously_certified_periods": {
            "minimum_possible_one_run_period": 20,
            "period_multiple": 4, "growth_multiple": 5,
            "lower_growth_bound": "p/3", "upper_growth_bound": "p/2"},
        "boundary_width_bound": None,
        "proof_document": "docs/exterior-growth-bounds.md",
        "limitations": ["Endpoint paths are necessary, not sufficient for a full digit or carry orbit.",
                        "No new Lychrel family is asserted; other growing-block languages are not excluded."]}
    target = ROOT/"results/exterior_growth_bounds.json"
    target.write_text(json.dumps(result, separators=(",", ":"))+"\n", encoding="utf-8")
    print(json.dumps({"output": str(target), "status": result["status"],
                      "period_sixteen_representatives": sum(group["representative_count"] for group in groups)}))


if __name__ == "__main__":
    main()
