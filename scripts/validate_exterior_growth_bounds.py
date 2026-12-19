"""Audit endpoint potential certificates without importing their generator."""

from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from math import comb, gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main():
    source = ROOT/"results/exterior_growth_bounds.json"
    data = json.loads(source.read_text())
    expected_edges = set()
    for low in range(6):
        for high in range(1, 6):
            for carry in (0, 1):
                total = low+high
                overflow, leading = divmod(total+carry, 6)
                target_high = overflow if overflow else leading
                expected_edges.add(((low, high), (total % 6, target_high), carry, overflow))
    checks = 0
    for bound in data["endpoint_cycle_bounds"]:
        assert bound["certified"] and bound["base"] == 6
        assert len(bound["potentials"]) == 30 and len(bound["edges"]) == 60
        potentials = {tuple(row["state"]): row["value"] for row in bound["potentials"]}
        assert set(potentials) == {(low, high) for low in range(6) for high in range(1, 6)}
        assert {tuple(map(tuple, (e["source"], e["target"])))+(e["interior_high_carry"],e["overflow"])
                for e in bound["edges"]} == expected_edges
        for edge in bound["edges"]:
            slack = (bound["growth_coefficient"]*edge["overflow"]+bound["period_coefficient"]
                     +potentials[tuple(edge["source"])]-potentials[tuple(edge["target"])])
            assert slack == edge["reduced_cost"] and slack >= 0
            checks += 1
    assert {(b["growth_coefficient"], b["period_coefficient"])
            for b in data["endpoint_cycle_bounds"]} == {(3, -1), (-2, 1)}
    for walk in data["tight_endpoint_walks"]:
        assert walk["states"][0] == walk["states"][-1]
        assert len(walk["interior_high_carries"]) == walk["period"]
        growth = 0
        for left, right, carry in zip(walk["states"], walk["states"][1:], walk["interior_high_carries"]):
            choices = [edge for edge in expected_edges if edge[:3] == (tuple(left), tuple(right), carry)]
            assert len(choices) == 1
            growth += choices[0][3]
        assert growth == walk["growth"]
    profile = data["period_sixteen"]
    assert gcd(2**16-1, 5) == profile["modular_required_growth_multiple"] == 5
    assert profile["modular_admissible_growths"] == [5, 10, 15]
    bound_survivors = [g for g in range(1, 17) if 3*g-16 >= 0 and 16-2*g >= 0]
    assert bound_survivors == profile["endpoint_possible_growths"] == [6, 7, 8]
    assert not set(bound_survivors).intersection(profile["modular_admissible_growths"])
    assert profile["modular_and_endpoint_growth_intersection"] == []
    for group in profile["groups"]:
        growth = group["growth"]
        orbits = Counter()
        for indexes in combinations(range(16), growth):
            word = tuple(int(i in indexes) for i in range(16))
            representative = min(word[shift:]+word[:shift] for shift in (0, 4, 8, 12))
            orbits[representative] += 1
        assert {tuple(word) for word in group["representative_patterns"]} == set(orbits)
        assert len(group["representative_patterns"]) == len(orbits) == group["representative_count"]
        assert {int(k): v for k, v in group["orbit_size_counts"].items()} == dict(Counter(orbits.values()))
        assert group["original_pattern_count"] == sum(orbits.values()) == comb(16, growth)
        assert 3*growth-16 < 0 or 16-2*growth < 0
    assert profile["nonzero_overflow_patterns"] == 65535
    assert profile["modular_excluded_pattern_count"] == 53143
    # Independent Boolean endpoint propagation validates the longer scan.
    next_profile = data["next_period_twenty"]
    words = Counter()
    for indexes in combinations(range(20), 10):
        word = tuple(int(i in indexes) for i in range(20))
        words[min(word[shift:]+word[:shift] for shift in (0, 4, 8, 12, 16))] += 1
    adjacency = {}
    states = sorted({edge[0] for edge in expected_edges})
    for state in states:
        for overflow in (0, 1):
            adjacency[state, overflow] = {edge[1] for edge in expected_edges
                                          if edge[0] == state and edge[3] == overflow}
    def admits_cycle(word):
        for start in states:
            reached = {start}
            for overflow in word:
                reached = set().union(*(adjacency[state, overflow] for state in reached))
                if not reached:
                    break
            if start in reached:
                return True
        return False
    survivors = {word for word in words if admits_cycle(word)}
    assert len(words) == next_profile["rotation_representatives_scanned"] == 36956
    assert len(survivors) == next_profile["endpoint_surviving_representative_count"] == 182
    assert survivors == {tuple(word) for word in next_profile["endpoint_surviving_representatives"]}
    assert sum(words[word] for word in survivors) == next_profile["endpoint_surviving_original_pattern_count"]
    result = {"status": "independent_exterior_growth_bound_audit_passed",
              "source_sha256": sha256(source.read_bytes()).hexdigest(),
              "complete_endpoint_edge_sets_checked": 2, "integer_edge_inequalities_checked": checks,
              "endpoint_states": 30, "endpoint_transitions": 60,
              "modular_pattern_exclusions": 53143, "endpoint_bound_pattern_exclusions": 12392,
              "all_65535_period_sixteen_patterns_excluded": True,
              "period_twenty_endpoint_representatives_checked": len(words),
              "period_twenty_endpoint_surviving_representatives": len(survivors),
              "scope": "Every finite boundary width for base-six one-run period sixteen.",
              "proof_document": "docs/exterior-growth-bounds.md"}
    target = ROOT/"results/exterior_growth_bounds_validation.json"
    target.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
