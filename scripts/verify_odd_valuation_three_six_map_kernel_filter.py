"""Exhaust the first six Q maps of K3(T) on an unbounded integer domain.

The symbolic producer uses affine digit columns and exact integer half-planes.
Its finite controls instead use complete integers and width-aware reversal.
No historical producer or test suite is rerun.
"""

from fractions import Fraction
from hashlib import sha256
from math import ceil, floor, gcd
from pathlib import Path
import json


ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "results/odd_valuation_three_six_map_kernel_filter.json"
BASE = (16, 0, 3)  # m=8t+1, b=16t+3, T=2k+1.
TOP = (16, 0, 2)
EXPECTED_SIX = [
    (17, 15), (25, 47), (41, 37), (57, 109), (65, 5), (65, 13),
    (73, 33), (73, 97), (73, 115), (81, 67), (81, 77), (97, 117),
    (105, 61), (105, 153), (105, 179), (113, 207), (113, 221),
    (137, 97), (145, 139),
]


def add(left, right):
    return tuple(x + y for x, y in zip(left, right))


def scale(row, factor):
    return tuple(factor * x for x in row)


def normalize(row):
    """Preserve exactly the INTEGER solutions of a*t+b*k+c >= 0."""
    divisor = gcd(*row[:2])
    if not divisor:
        return row
    return (row[0] // divisor, row[1] // divisor, row[2] // divisor)


def projected_interval(rows):
    """Exact rational projection after integer-valid row normalization.

    None means that this containing rational domain is empty. Otherwise
    return its lower and upper t endpoints, allowing an infinite endpoint.
    No nonempty rational domain is asserted to contain an integer point.
    """
    rows = [normalize(row) for row in rows]
    positive = [row for row in rows if row[1] > 0]
    negative = [row for row in rows if row[1] < 0]
    univariate = [(row[0], row[2]) for row in rows if row[1] == 0]
    for pos in positive:
        for neg in negative:
            univariate.append((-neg[1] * pos[0] + pos[1] * neg[0],
                               -neg[1] * pos[2] + pos[1] * neg[2]))
    lower = upper = None
    for coefficient, constant in univariate:
        if not coefficient:
            if constant < 0:
                return None
        elif coefficient > 0:
            bound = Fraction(-constant, coefficient)
            lower = bound if lower is None else max(lower, bound)
        else:
            bound = Fraction(-constant, coefficient)
            upper = bound if upper is None else min(upper, bound)
    if lower is not None and upper is not None and lower > upper:
        return None
    return lower, upper


def infeasible(rows):
    return projected_interval(rows) is None


def simplify(rows):
    """Drop only inequalities proved redundant for integer t,k."""
    assert not infeasible(rows)
    assert all(row[2] >= 0 for row in rows if row[:2] == (0, 0))
    rows = sorted(set(normalize(row) for row in rows if row[:2] != (0, 0)))
    for row in list(rows):
        others = rows.copy()
        others.remove(row)
        # The affine expression is integer, so violation is <= -1.
        violation = add(scale(row, -1), (0, 0, -1))
        if infeasible(others + [violation]):
            rows.remove(row)
    return tuple(rows)


def reversal_addition(digits, initial_carry, domain):
    """Enumerate both legal carry values at every addition column."""
    states = [([], initial_carry, domain)]
    for low, high in zip(digits, reversed(digits)):
        following = []
        for built, carry, current in states:
            total = add(add(low, high), (0, 0, carry))
            for outgoing in (0, 1):
                digit = add(total, scale(BASE, -outgoing))
                refined = current + (digit, add(TOP, scale(digit, -1)))
                if not infeasible(refined):
                    following.append((built + [digit], outgoing, refined))
        states = following
    return states


def canonical_hash(value):
    return sha256(json.dumps(value, separators=(",", ":")).encode()).hexdigest()


def bounded_integer_points(domain):
    projected = projected_interval(domain)
    assert projected is not None
    lower, upper = projected
    assert lower is not None and upper is not None
    assert upper <= 18  # The resulting finite check is forced, not chosen.
    points = []
    for t in range(max(1, ceil(lower)), floor(upper) + 1):
        lows = [0]
        highs = [8 * t]
        for a, b, c in domain:
            if b > 0:
                lows.append(ceil(Fraction(-a * t - c, b)))
            elif b < 0:
                highs.append(floor(Fraction(-a * t - c, b)))
            else:
                assert a * t + c >= 0
        for k in range(max(lows), min(highs) + 1):
            assert all(a * t + b * k + c >= 0 for a, b, c in domain)
            points.append((8 * t + 1, 2 * k + 1))
    return {"t_projection": [str(lower), str(upper)], "integer_m_T": points}


def symbolic_classification():
    # These two exact domains partition t>=1, 0<=k<=8t.
    # At T<m, K3 digits are [2T+1,2T,0]. Otherwise they are
    # [2(T-m),2(T-m),1]. Digits are always least significant first.
    live = [
        ([(0, 4, 3), (0, 4, 2), (0, 0, 0)],
         ((1, 0, -1), (0, 1, 0), (4, -1, -1))),
        ([(-16, 4, 0), (-16, 4, 0), (0, 0, 1)],
         ((1, 0, -1), (0, 1, 0), (8, -1, 0), (-4, 1, 0))),
    ]
    layers = []
    all_failed = []
    for step in range(1, 7):
        following = []
        failed = []
        for digits, domain in live:
            for first, carry, refined in reversal_addition(digits, 0, domain):
                refined = simplify(refined)
                if carry:
                    failed.append({"source_digits": digits,
                                   "first_sum_digits": first,
                                   "domain_nonnegative": refined})
                    continue
                for second, final, output_domain in reversal_addition(first, 1, refined):
                    following.append((second + [(0, 0, final)], simplify(output_domain)))
        live = following
        layers.append({"map": step, "surviving_cells": len(live),
                       "failure_containing_cells": len(failed),
                       "complete_surviving_cells_sha256": canonical_hash(live)})
        all_failed.append(failed)
    assert [row["surviving_cells"] for row in layers] == [9, 27, 159, 667, 4593, 27115]
    assert [len(rows) for rows in all_failed] == [0, 1, 0, 0, 1, 32]
    second = all_failed[1][0]["domain_nonnegative"]
    assert second == ((-8, 1, 0), (-7, 1, -1), (8, -1, 0))
    # This is exactly k=8t, t>=1, hence T=2m-1.
    for row in all_failed[4] + all_failed[5]:
        row["exact_integer_reduction"] = bounded_integer_points(row["domain_nonnegative"])
    assert not all_failed[4][0]["exact_integer_reduction"]["integer_m_T"]
    sixth = sorted(point for row in all_failed[5]
                   for point in row["exact_integer_reduction"]["integer_m_T"])
    assert sixth == EXPECTED_SIX
    return {"parameterization": "m=8t+1, T=2k+1; integers t>=1, 0<=k<=8t",
            "layers": layers, "complete_failure_containing_cells": all_failed,
            "second_map_failure": "T=2m-1 for every m=8t+1, t>=1",
            "sixth_map_failure_pairs": sixth}


def reverse_integer(value, width, base):
    answer = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        answer = answer * base + digit
    assert not value
    return answer


def first_failure_integer(m, parameter, horizon=6):
    base = 2 * m + 1
    value = 2 * parameter * (base + 1) + 1
    width = 3
    for step in range(1, horizon + 1):
        first = value + reverse_integer(value, width, base)
        if first >= base ** width:
            return step
        value = first + reverse_integer(first, width, base) + 1
        width += 1
    return None


def expected_failure(m, parameter):
    if parameter == 2 * m - 1:
        return 2
    return 6 if (m, parameter) in EXPECTED_SIX else None


def independent_integer_controls():
    count = 0
    failures = []
    for m in range(9, 1026, 8):
        for parameter in range(1, 2 * m, 2):
            actual = first_failure_integer(m, parameter)
            assert actual == expected_failure(m, parameter), (m, parameter, actual)
            count += 1
            if actual:
                failures.append((m, parameter, actual))
    large_count = 0
    large_parameters = (1753, 7633, 112345, 786433, 8 * 10**6 + 1, 8 * 10**18 + 1)
    for m in large_parameters:
        # Sparse checks near rational boundaries and both endpoint digits.
        labels = {1, 3, m - 2, m, m + 2, 2 * m - 3, 2 * m - 1}
        for denominator in (2, 4, 8, 16, 32, 64):
            for numerator in range(1, denominator):
                center = (2 * m * numerator // denominator) | 1
                labels.update(parameter for parameter in (center - 2, center, center + 2)
                              if 1 <= parameter <= 2 * m - 1)
        for parameter in sorted(labels):
            assert first_failure_integer(m, parameter) == expected_failure(m, parameter)
            large_count += 1
    return {"complete_m_range": "9,17,...,1025", "complete_kernels": count,
            "failures": failures, "large_m_values": large_parameters,
            "large_m_selected_kernels": large_count,
            "method": "integer addition and exact retained-width reversal; no symbolic carry engine"}


def main():
    symbolic = symbolic_classification()
    controls = independent_integer_controls()
    result = {
        "status": "unbounded_six_map_kernel_failure_classification",
        "symbolic": symbolic, "independent_integer_controls": controls,
        "scope": "all m=1 mod8 with m>=9, regardless of stationary root existence",
        "general_return_graph_acyclicity_asserted": False,
        "arbitrary_Q_termination_asserted": False,
        "ordinary_lychrel_construction_asserted": False,
        "historical_producers_or_tests_rerun": False,
        "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    REPORT.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"report": str(REPORT.relative_to(ROOT)),
                      "symbolic_layers": len(symbolic["layers"]),
                      "finite_sixth_map_pairs": len(EXPECTED_SIX),
                      "complete_integer_controls": controls["complete_kernels"],
                      "large_m_selected_controls": controls["large_m_selected_kernels"]}))


if __name__ == "__main__":
    main()
