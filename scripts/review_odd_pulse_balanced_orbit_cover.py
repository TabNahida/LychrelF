"""Independently check the balanced orbit cover on an integer endpoint grid.

This reviewer implementation imports neither the author's graph builder nor
an optimization solver. It writes only its own review report.
"""

from __future__ import annotations

import bisect
import hashlib
import json
from collections import Counter, deque
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
DENOMINATOR = 15 * 4096
CERTIFICATE = "results/odd_pulse_balanced_orbit_cover_certificate.json"
REPORT = "results/odd_pulse_balanced_orbit_cover_independent_review.json"
BASELINE = "results/short_orbit_pulse_checkpoint_verification.json"
BASELINE_HASH = "f29d549c844fd99ff49e829c715bba5ad60acd1ebf3360076b24649a3ec9061e"


def digest(relative: str) -> str:
    return hashlib.sha256((ROOT / relative).read_bytes()).hexdigest()


def reconstruct_graph() -> tuple[list[int], dict[int, list[int]], dict[int, tuple[int, ...]]]:
    """Construct the entire graph on the lattice with denominator 61440."""
    denominator = DENOMINATOR
    core = [(57, 91), (165, 199), (313, 347), (421, 455)]
    centres = [9, 23, 41, 55]
    hole = []
    for (left, right), centre in zip(core, centres):
        hole.extend([(8 * left, 64 * centre - 1), (64 * centre + 1, 8 * right)])
    assert hole == [
        (456, 575), (577, 728), (1320, 1471), (1473, 1592),
        (2504, 2623), (2625, 2776), (3368, 3519), (3521, 3640),
    ]
    assert {(4096 - b, 4096 - a) for a, b in hole} == set(hole)
    pullbacks = [
        ((15 // multiplier) * (a + k * 4096),
         (15 // multiplier) * (b + k * 4096))
        for multiplier in (3, 5)
        for k in range(multiplier)
        for a, b in hole
    ]
    endpoints = {i * denominator // 4 for i in range(5)}
    endpoints.update(x for pair in pullbacks for x in pair)
    endpoints.update(
        i * denominator // (multiplier * 256)
        for multiplier in (3, 5)
        for i in range(multiplier * 256 + 1)
    )
    pending = deque(endpoints)
    while pending:
        image = 4 * pending.popleft() % denominator
        if image not in endpoints:
            endpoints.add(image)
            pending.append(image)
    ordered = sorted(endpoints)
    assert all(4 * endpoint % denominator in endpoints for endpoint in ordered)
    safe = {
        i for i, (a, b) in enumerate(zip(ordered, ordered[1:]))
        if not any(2 * left < a + b < 2 * right for left, right in pullbacks)
    }
    adjacency = {}
    labels = {}
    for i in safe:
        a, b = ordered[i], ordered[i + 1]
        branch = (4 * a) // denominator
        assert 4 * b <= (branch + 1) * denominator
        left, right = 4 * a - branch * denominator, 4 * b - branch * denominator
        assert left in endpoints and right in endpoints
        lo = bisect.bisect_left(ordered, left)
        hi = bisect.bisect_left(ordered, right)
        adjacency[i] = [j for j in range(lo, hi) if j in safe]
        labels[i] = tuple(
            (multiplier * 256 * (a + b) // (2 * denominator)) % 256
            for multiplier in (3, 5)
        )
        for multiplier, label in zip((3, 5), labels[i]):
            # Both open-interval limits have the same histogram-bin label.
            assert multiplier * 256 * a // denominator == (multiplier * 256 * b - 1) // denominator
            assert multiplier * 256 * a // denominator % 256 == label
    return ordered, adjacency, labels


def origin_component(adjacency: dict[int, list[int]]) -> set[int]:
    """Intersect forward and reverse reachability, independently of Tarjan."""
    reverse: dict[int, list[int]] = {i: [] for i in adjacency}
    for i, successors in adjacency.items():
        for j in successors:
            reverse[j].append(i)

    def reachable(graph: dict[int, list[int]]) -> set[int]:
        seen = {0}
        pending = deque([0])
        while pending:
            for j in graph[pending.popleft()]:
                if j not in seen:
                    seen.add(j)
                    pending.append(j)
        return seen

    return reachable(adjacency) & reachable(reverse)


def main() -> None:
    assert digest(BASELINE) == BASELINE_HASH
    endpoints, adjacency, labels = reconstruct_graph()
    component = origin_component(adjacency)
    edges = [(i, j) for i in component for j in adjacency[i] if j in component]
    certificate_file = json.loads((ROOT / CERTIFICATE).read_text())
    assert certificate_file["format"] == "integer_balanced_orbit_dual_v1"
    certificate = certificate_file["certificates"]["punctured"]
    assert certificate["depth"] == 4 and certificate["puncture"] == 4096
    assert certificate["exit_lower_bound"] >= 1
    potential = {int(i): value for i, value in certificate["potential"].items()}
    weights = certificate["bin_weights"]
    assert set(potential) == component and len(weights) == 256
    assert all(type(value) is int for value in list(potential.values()) + weights)
    costs = {}
    for i, j in edges:
        a, b = labels[i]
        cost = potential[i] - potential[j] + weights[a] - weights[b]
        required = certificate["exit_lower_bound"] if i == 0 and j != 0 else 0
        assert cost >= required, (i, j, cost, required)
        costs[i, j] = cost
    assert endpoints[0] == 0 and endpoints[1] * 1280 == DENOMINATOR
    assert (len(endpoints), len(adjacency), sum(map(len, adjacency.values()))) == (1953, 1024, 2160)
    assert (len(component), len(edges)) == (386, 852)
    authored_report = json.loads((ROOT / "results/odd_pulse_balanced_orbit_cover.json").read_text())
    authored_bindings = authored_report["source_sha256"]
    assert all(digest(relative) == expected for relative, expected in authored_bindings.items())
    sources = [
        BASELINE,
        "docs/odd-pulse-balanced-orbit-cover.md",
        "scripts/validate_odd_pulse_balanced_orbit_cover.py",
        CERTIFICATE,
        "results/odd_pulse_balanced_orbit_cover.json",
        "docs/odd-pulse-balanced-orbit-cover-review.md",
        "scripts/review_odd_pulse_balanced_orbit_cover.py",
    ]
    report = {
        "status": "independent_integer_lattice_graph_and_dual_passed",
        "common_endpoint_denominator": DENOMINATOR,
        "endpoints": len(endpoints),
        "safe_atoms": len(adjacency),
        "edges": sum(map(len, adjacency.values())),
        "origin_component_vertices": len(component),
        "origin_component_edges": len(edges),
        "origin_atom": "(0,1/1280)",
        "origin_outgoing": [
            {"target": j, "cost": costs[0, j]}
            for j in adjacency[0] if j in component
        ],
        "cost_histogram": dict(sorted(Counter(costs.values()).items())),
        "minimum_exit_cost": min(cost for (i, j), cost in costs.items() if i == 0 and j != 0),
        "potential_max_abs": max(map(abs, potential.values())),
        "weights_max_abs": max(map(abs, weights)),
        "authored_graph_code_imported": False,
        "optimization_solver_used": False,
        "historical_suite_rerun": False,
        "independent_review_scope": "Punctured scaled-coset orbit encounter theorem and integer dual certificate.",
        "authored_report_source_bindings_checked": len(authored_bindings),
        "source_sha256": {relative: digest(relative) for relative in sources},
    }
    (ROOT / REPORT).write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: report[key] for key in (
        "status", "endpoints", "safe_atoms", "edges",
        "origin_component_vertices", "origin_component_edges", "minimum_exit_cost",
    )}))


if __name__ == "__main__":
    main()
