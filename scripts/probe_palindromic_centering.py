"""Test a carry-dependent translation to the fixed quadratic rotation.

The candidate centering must hold on every admissible state, not merely
on states reachable from an outer boundary. This restricted hypothesis
is rejected by exact linear constraints; other invariants remain open.
"""

from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

from palindromic_core_recurrence import palindromic_edges

ROOT = Path(__file__).resolve().parents[1]
A = ((F(-3, 4), F(-1, 2)), (F(1, 2), F(-1)))
AINV = ((F(-1), F(1, 2)), (F(-1, 2), F(-3, 4)))
IDENTITY = ((F(1), F(0)), (F(0), F(1)))


def mv(matrix, vector):
    return tuple(sum(matrix[i][j]*vector[j] for j in range(2)) for i in range(2))


def mm(left, right):
    return tuple(tuple(sum(left[i][k]*right[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))


def add(left, right):
    return tuple(x+y for x, y in zip(left, right))


def probe(base):
    edges = set()
    for p, t in product(range(base), repeat=2):
        for carries in product((0, 1), repeat=6):
            for h in ((0, 1), (1, 0)):
                state = (p, t)+carries+h
                for target, _, _, _ in palindromic_edges(base, state):
                    delta = add(target[:2], tuple(-x for x in mv(A, (p, t))))
                    edges.add((state[2:], target[2:], delta))
    graph = {}
    for source, target, delta in sorted(edges):
        # With z=x+q(carry), centering requires q(target)=A*q(source)-delta.
        graph.setdefault(source, []).append((target, A, tuple(-x for x in delta)))
        graph.setdefault(target, []).append((source, AINV, mv(AINV, delta)))
    expressions = {}
    for root in sorted(graph):
        if root in expressions:
            continue
        expressions[root] = IDENTITY, (F(0), F(0))
        pending, equations = [root], []
        while pending:
            source = pending.pop()
            matrix, offset = expressions[source]
            for target, linear, delta in graph[source]:
                next_matrix, next_offset = mm(linear, matrix), add(mv(linear, offset), delta)
                if target not in expressions:
                    expressions[target] = next_matrix, next_offset
                    pending.append(target)
                    continue
                old_matrix, old_offset = expressions[target]
                for i in range(2):
                    equations.append([old_matrix[i][j]-next_matrix[i][j] for j in range(2)]
                                     +[next_offset[i]-old_offset[i]])
        pivots, originals = [], []
        for original in equations:
            equation = original[:]
            for column, row in pivots:
                factor = equation[column]
                equation = [x-factor*y for x, y in zip(equation, row)]
            column = next((i for i in range(2) if equation[i]), None)
            if column is None:
                if equation[2]:
                    return {"base": base, "carry_edges": len(edges), "consistent": False,
                            "component_root": root,
                            "inconsistent_equations_in_root_coordinates":
                                [list(map(str, row)) for row in originals+[original]],
                            "eliminated_contradiction": list(map(str, equation))}
            else:
                factor = equation[column]
                pivots.append((column, [x/factor for x in equation]))
                pivots.sort()
                originals.append(original)
    return {"base": base, "carry_edges": len(edges), "consistent": True}


def main():
    rows = [probe(base) for base in (2, 4, 6, 10)]
    assert all(not row["consistent"] for row in rows)
    result = {"status": "global_carry_dependent_centering_rejected_in_selected_bases",
              "matrix": [list(map(str, row)) for row in A], "rows": rows,
              "recurrence_sha256": sha256((ROOT/"scripts/palindromic_core_recurrence.py").read_bytes()).hexdigest(),
              "scope": "Translation depending only on the eight carries, with fixed linear part A, on every admissible folded state. Reachable-only centerings, nonlinear invariants, and restricted carry paths are not decided."}
    (ROOT/"results/palindromic_centering_probe.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
