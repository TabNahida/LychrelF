"""Audit the failed carry-dependent modular centering route.

The four-step base-50 path is checked with the independent 256-carry
column solver. Rational specialization at b=1 is recorded separately;
a rational solution is not silently reduced modulo a nonunit denominator.
"""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import gcd, lcm
from pathlib import Path

from probe_palindromic_forest_invariants import (
    A, matrix_vector, path_to, reachable_graph,
)

ROOT = Path(__file__).resolve().parents[1]


def translation(base, source, target):
    cl, cr, dl, dr, el, er, hl, hr = source
    nl, nr, ml, mr, ol, ore, pl, pr = target
    return (F(-hl-el-ore-2*dl-2*cl-2*nr
              + base*(hr+2*er+2*ml+2*nl+2*cr), 4),
            F(-hl-el-ore-2*dl+2*mr
              + base*(hr+2*er+2*ml-2*dr), 2))


def rational_centering(edges):
    """Solve q(target)-A*q(source)=-delta_1 with exact row witnesses."""
    vertices = sorted({c for edge in edges for c in edge})
    index = {c: i for i, c in enumerate(vertices)}
    count = 2*len(vertices)
    equations, pivots = [], {}
    for source, target in sorted(edges):
        for coordinate in range(2):
            row = [F(0)]*(count+1)
            row[2*index[target]+coordinate] += 1
            for j in range(2):
                row[2*index[source]+j] -= A[coordinate][j]
            row[-1] = -translation(1, source, target)[coordinate]
            equations.append(row[:])
            combination = {len(equations)-1: F(1)}
            for pivot, (old, witness) in sorted(pivots.items()):
                scale = row[pivot]
                if not scale:
                    continue
                row = [x-scale*y for x, y in zip(row, old)]
                for key, value in witness.items():
                    combination[key] = combination.get(key, F(0))-scale*value
                    if not combination[key]:
                        del combination[key]
            pivot = next((i for i in range(count) if row[i]), None)
            if pivot is None:
                if not row[-1]:
                    continue
                combined = [sum(value*equations[i][j] for i, value in combination.items())
                            for j in range(count+1)]
                assert combined == row and not any(row[:-1])
                return {"consistent_over_rationals": False, "rank": len(pivots),
                        "variables": count, "vertices": vertices,
                        "contradiction_equations": [equations[i] for i in combination],
                        "contradiction_multipliers": list(combination.values()),
                        "nonzero_residual": row[-1]}
            scale = row[pivot]
            pivots[pivot] = ([v/scale for v in row],
                             {i: v/scale for i, v in combination.items()})
    solution = [F(0)]*count
    for pivot, (row, _) in sorted(pivots.items(), reverse=True):
        solution[pivot] = row[-1]-sum(row[i]*solution[i] for i in range(pivot+1, count))
    assert all(sum(x*y for x, y in zip(row[:-1], solution)) == row[-1]
               for row in equations)
    return {"consistent_over_rationals": True, "rank": len(pivots),
            "variables": count, "vertices": vertices,
            "solution_by_vertex": [solution[i:i+2] for i in range(0, count, 2)],
            "solution_denominator_lcm": lcm(*(v.denominator for v in solution))}


def residue(value, modulus):
    return value.numerator*pow(value.denominator, -1, modulus) % modulus


def main():
    rows = []
    for base in (2, 14, 26, 50, 98, 146, 326, 1286, 1634):
        graph, parents = reachable_graph(base)
        carry_edges = {(s[2:], t[2:]) for s in graph for t in graph[s]}
        for source in graph:
            for target in graph[source]:
                moved = matrix_vector(A, source[:2])
                delta = translation(base, source[2:], target[2:])
                assert tuple(x+y for x, y in zip(moved, delta)) == target[:2]
        rational = rational_centering(carry_edges)
        modular = {"modulus": base-1, "status": "not_inferred_from_rational_result"}
        if (rational["consistent_over_rationals"]
                and gcd(rational["solution_denominator_lcm"], base-1) == 1):
            centers = {tuple(c): tuple(residue(v, base-1) for v in values)
                       for c, values in zip(rational["vertices"], rational["solution_by_vertex"])}
            for source, target in carry_edges:
                rotated = matrix_vector(A, centers[source])
                delta = translation(base, source, target)
                assert tuple(residue(x-y, base-1) for x, y in zip(rotated, delta)) == centers[target]
            modular = {"modulus": base-1, "status": "every_edge_verified",
                       "centers_in_vertex_order": [centers[tuple(c)] for c in rational["vertices"]]}
        rows.append({"base": base, "reachable_states": len(graph),
                     "carry_edges": len(carry_edges), **rational,
                     "modular_centering": modular})
        if base == 50:
            graph50, parents50 = graph, parents

    path = [
        (2, 31, 0, 0, 0, 0, 1, 1, 0, 1),
        (20, 45, 0, 0, 0, 1, 1, 1, 1, 0),
        (12, 15, 0, 0, 1, 1, 1, 0, 0, 1),
        (20, 14, 0, 0, 1, 0, 0, 1, 1, 0),
        (2, 44, 0, 0, 0, 0, 1, 1, 0, 1),
    ]
    assert path[0][2:] == path[-1][2:]
    assert all(t in graph50[s] for s, t in zip(path, path[1:]))
    boundary_path = path_to(path[0], parents50)
    assert all(t in graph50[s] for s, t in zip(boundary_path, boundary_path[1:]))
    columns = []
    for unit in ((1, 0), (0, 1)):
        value = unit
        for _ in range(4):
            value = matrix_vector(A, value)
        columns.append(tuple(residue(v, 7) for v in value))
    assert columns == [(1, 0), (0, 1)]
    shift = tuple((y-x) % 7 for x, y in zip(path[0][:2], path[-1][:2]))
    assert shift == (0, 6)
    delta_sum = (F(0), F(0))
    for source, target in zip(path, path[1:]):
        rotated = matrix_vector(A, delta_sum)
        delta = translation(50, source[2:], target[2:])
        delta_sum = tuple(x+y for x, y in zip(rotated, delta))
    assert tuple(residue(v, 7) for v in delta_sum) == shift
    report = {"status": "independent_column_audit_passed",
              "scope": "Carry-only translation to A fails modulo 7 and hence modulo 49 on the base-50 boundary-reachable palindromic graph.",
              "rational_specialization_scope": "b=1 over Q; modular claims require the separately verified reduction.",
              "rational_specializations": rows,
              "modular_obstruction": {"base": 50, "modulus": 7,
                  "state_path": path, "boundary_path_to_start": boundary_path,
                  "fourth_power_columns_mod_7": columns,
                  "digit_displacement_mod_7": shift,
                  "composed_translation_over_rationals": delta_sum},
              "sources_sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                  for p in (Path(__file__), ROOT/"scripts/probe_palindromic_forest_invariants.py",
                            ROOT/"scripts/validate_core_return_automaton.py")}}
    (ROOT/"results/modular_carry_centering.json").write_text(
        json.dumps(report, indent=2, default=str)+"\n")
    print(json.dumps({"modular_obstruction": shift, "bases_checked": len(rows),
                      "reachable_states_checked": sum(r["reachable_states"] for r in rows)}))


if __name__ == "__main__":
    main()
