"""Independent endpoint-edge reconstruction and exact cycle-mean audit.

This script imports no implementation from the package or generating script.
"""

from fractions import Fraction
from hashlib import sha256
import json
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def endpoint_graph(base):
    edges = []
    for low in range(base):
        for high in range(1, base):
            for carry in (0, 1):
                # The low and high columns of a literal two-column addition;
                # the intervening high carry is allowed independently.
                low_column = low+high
                high_column = high+low+carry
                target = (low_column % base,
                          high_column if high_column < base else high_column//base)
                edges.append(((low, high), target, int(high_column >= base)))
    # After one step all endpoints lie in this much smaller closed set.
    vertices = sorted({target for _, target, _ in edges})
    kept = [(u, v, d) for u, v, d in edges if u in set(vertices)]
    index = {v: i for i, v in enumerate(vertices)}
    return vertices, [(index[u], index[v], d) for u, v, d in kept], edges


def minimum_mean(n, edges, sign):
    # Karp's exact minimum-cycle-mean formula, with a zero-cost virtual
    # source reaching every vertex. Negating costs gives the maximum.
    distances = [[0]*n]
    for _ in range(n):
        row = [10**9]*n
        for source, target, overflow in edges:
            row[target] = min(row[target], distances[-1][source]+sign*overflow)
        assert max(row) < 10**9
        distances.append(row)
    return sign*min(max(Fraction(distances[n][v]-distances[k][v], n-k)
                        for k in range(n)) for v in range(n))


def main():
    source = ROOT/"results/universal_exterior_growth.json"
    data = json.loads(source.read_text())
    rows = {row["base"]: row for row in data["rows"]}
    means, edge_count, scalar_checks = [], 0, 0
    for base in range(2, 65):
        vertices, edges, raw = endpoint_graph(base)
        lower, upper = minimum_mean(len(vertices), edges, 1), minimum_mean(len(vertices), edges, -1)
        assert str(lower) == rows[base]["minimum_growth_rate"]
        assert str(upper) == rows[base]["maximum_growth_rate"]
        for original, target, overflow in raw:
            s = sum(original)
            possible = {2*s, 2*s+1} if not overflow else {s % base+1}
            assert sum(target) in possible
            scalar_checks += 1
        edge_count += len(edges)
        means.append({"base": base, "states_after_one_step": len(vertices),
                      "minimum_cycle_mean": str(lower), "maximum_cycle_mean": str(upper)})
    witness_steps = 0
    for row in data["rows"]+data["large_base_checks"]:
        base = row["base"]
        for name, rate in (("lower_tight_walk", "minimum_growth_rate"),
                           ("upper_tight_walk", "maximum_growth_rate")):
            walk = row[name]
            assert walk["states"][0] == walk["states"][-1]
            assert len(walk["states"]) == walk["period"]+1
            assert Fraction(walk["growth"], walk["period"]) == Fraction(row[rate])
            for i, carry in enumerate(walk["high_carries"]):
                low, high = walk["states"][i]
                total = low+high
                overflow = int(total+carry >= base)
                assert walk["states"][i+1] == [total % base, 1 if overflow else total+carry]
                assert walk["overflows"][i] == overflow
                witness_steps += 1
            assert sum(walk["overflows"]) == walk["growth"]
    _, _, binary_edges = endpoint_graph(2)
    binary_repetitions = []
    for repetitions in range(1, 17):
        pattern = [1, 1, 1, 1, 1, 1, 0]*repetitions
        for start in ((0, 1), (1, 1)):
            frontier = {start}
            for bit in pattern:
                frontier = {target for source, target, overflow in binary_edges
                            if source in frontier and overflow == bit}
            assert start not in frontier
        binary_repetitions.append(repetitions)
    for row in data["unit_bulk_one_run_lower_bounds"]:
        base, period = row["base"], row["necessary_minimum_period_from_these_filters"]
        allowed = []
        for p in range(1, period+1):
            if pow(2, p, base-1) != 1:
                continue
            growths = [g for g in range(1, p+1)
                       if g % gcd(2**p-1, base-1) == 0
                       and Fraction(g, p) <= Fraction(rows[base]["maximum_growth_rate"])]
            if growths:
                allowed.append(p)
        assert allowed == [period]
    result = {"status": "independent_exact_cycle_mean_and_witness_audit_passed",
              "source_sha256": sha256(source.read_bytes()).hexdigest(),
              "imports_package_implementation": False, "means": means,
              "compact_graph_edges": edge_count, "full_endpoint_edges": scalar_checks,
              "witness_steps": witness_steps,
              "binary_unliftable_pattern_repetitions_checked": binary_repetitions,
              "unit_bulk_period_bound_rows_checked": len(data["unit_bulk_one_run_lower_bounds"]),
              "scope": "Exact cycle means in bases 2--64 and all recorded tight walks; universal proof is separate."}
    (ROOT/"results/universal_exterior_growth_validation.json").write_text(
        json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in result.items() if k != "means"}))


if __name__ == "__main__":
    main()
