"""Exact Boolean-carry search for a fixed affine word layout.

Only parameter zero and the closing target at parameter one are imposed.
An infeasible complete search excludes this layout at the proposed base;
a feasible assignment still needs the independent all-parameter verifier.
Fixed digit positions vary independently, while a growing run shares one
variable. This module currently requires full column rank in the digit
matrix so every digit is an affine rational function of the carries.
"""

from fractions import Fraction
from math import gcd, lcm

from .carry_skeletons import analyze_carry_skeleton
from .certificates import verify_affine_family
from .core import reverse_add


def _add(row, index, value):
    value += row.get(index, 0)
    if value:
        row[index] = value
    else:
        row.pop(index, None)


def prepare_carry_layout(reference_base, phases):
    """Build a carry-independent digit matrix from a certified reference."""
    report = analyze_carry_skeleton(reference_base, phases)
    count = report["digit_unknown_count"]
    pivots, weights, dependencies = {}, {}, []
    for number, equation in enumerate(report["equations"]):
        row = {term["index"]: Fraction(term["coefficient"])
               for term in equation["terms"] if term["index"] < count}
        combination = {number: Fraction(1)}
        while row:
            column = min(row)
            if column not in pivots:
                factor = row[column]
                pivots[column] = {i: value / factor for i, value in row.items()}
                weights[column] = {i: value / factor for i, value in combination.items()}
                break
            factor = row[column]
            for i, value in pivots[column].items():
                _add(row, i, -factor * value)
            for i, value in weights[column].items():
                _add(combination, i, -factor * value)
        if not row:
            dependencies.append(combination)
    if len(pivots) != count:
        raise ValueError("the digit matrix is rank deficient; this solver does not cover free digits")
    lookup = {(e["phase"], e["column_low_first"]): i
              for i, e in enumerate(report["equations"]) if not e.get("overflow_digit")}
    slots = []
    for (phase, column), row in lookup.items():
        if column:
            slots.append({"phase": phase, "carry_index": column,
                          "previous_equation": lookup[phase, column - 1],
                          "next_equation": row,
                          "reference_value": report["equations"][row]["carry_in"]})
    return {"reference": report, "phase_count": len(phases), "pivots": pivots,
            "weights": weights, "dependencies": dependencies, "slots": slots,
            "lookup": lookup}


def _combine(weights, rhs):
    result = {}
    for row, coefficient in weights.items():
        for i, value in rhs[row].items():
            _add(result, i, coefficient * value)
    return result


def _expressions(layout, base):
    count = len(layout["slots"])
    rhs = []
    for equation in layout["reference"]["equations"]:
        if equation.get("overflow_digit"):
            constant = 1
        elif (equation["phase"], equation["column_low_first"] + 1) not in layout["lookup"]:
            constant = base * equation["carry_out"]
        else:
            constant = 0
        rhs.append({count: Fraction(constant)} if constant else {})
    for i, slot in enumerate(layout["slots"]):
        rhs[slot["previous_equation"]][i] = Fraction(base)
        rhs[slot["next_equation"]][i] = Fraction(-1)
    digits = {}
    for column in sorted(layout["pivots"], reverse=True):
        result = _combine(layout["weights"][column], rhs)
        for i, coefficient in layout["pivots"][column].items():
            if i != column:
                for j, value in digits[i].items():
                    _add(result, j, -coefficient * value)
        digits[column] = result
    dependencies = [_combine(weights, rhs) for weights in layout["dependencies"]]
    return digits, dependencies


def _integer_expression(expression, constant_index):
    scale = lcm(*(x.denominator for x in expression.values()))
    constant = int(expression.get(constant_index, 0) * scale)
    terms = {i: int(x * scale) for i, x in expression.items() if i != constant_index}
    return terms, constant, scale


def _constraints(layout, base):
    digits, dependencies = _expressions(layout, base)
    count = len(layout["slots"])
    intervals, congruences = [], []
    for expression in dependencies:
        terms, constant, _ = _integer_expression(expression, count)
        intervals.append((terms, -constant, -constant))
    leading = {next(v["index"] for v in layout["reference"]["variables"] if v["phase"] == j)
               for j in range(layout["phase_count"])}
    for digit, expression in digits.items():
        terms, constant, scale = _integer_expression(expression, count)
        lower = scale if digit in leading else 0
        intervals.append((terms, lower - constant, (base - 1) * scale - constant))
        if scale > 1:
            congruences.append((terms, scale, (-constant) % scale))
    return digits, intervals, congruences


def _boolean_search(count, intervals, congruences, max_nodes):
    """Complete binary branching unless the explicit node limit is reached."""
    weights = [sum(i in terms for terms, _, _ in intervals) for i in range(count)]
    nodes, limited = 0, False

    def visit(values):
        nonlocal nodes, limited
        if nodes >= max_nodes:
            limited = True
            return None
        nodes += 1
        changed = True
        while changed:
            changed = False
            for terms, lower, upper in intervals:
                fixed = sum(a * values[i] for i, a in terms.items() if values[i] >= 0)
                unknown = [(i, a) for i, a in terms.items() if values[i] < 0]
                low = fixed + sum(min(0, a) for _, a in unknown)
                high = fixed + sum(max(0, a) for _, a in unknown)
                if low > upper or high < lower:
                    return None
                # Bounds may include other values fixed during this loop. Such
                # stale bounds are wider, so they can only weaken propagation.
                for i, a in unknown:
                    low_zero, high_zero = low - min(0, a), high - max(0, a)
                    zero = low_zero <= upper and high_zero >= lower
                    one = low_zero + a <= upper and high_zero + a >= lower
                    if not zero and not one:
                        return None
                    if zero != one:
                        value = int(one)
                        if values[i] >= 0 and values[i] != value:
                            return None
                        if values[i] < 0:
                            values[i] = value
                            changed = True
            for terms, modulus, target in congruences:
                fixed = sum(a * values[i] for i, a in terms.items() if values[i] >= 0)
                divisor = gcd(modulus, *(a for i, a in terms.items() if values[i] < 0))
                if (target - fixed) % divisor:
                    return None
        free = [i for i, value in enumerate(values) if value < 0]
        if not free:
            return values
        index = max(free, key=lambda i: weights[i])
        for value in (0, 1):
            child = values.copy()
            child[index] = value
            result = visit(child)
            if result is not None or limited:
                return result
        return None

    solution = visit([-1] * count)
    return solution, nodes, limited


def _candidate(layout, base, digit_values, carries):
    phases = [{"phase": j, "digits_most_first": [], "initial_lengths": [],
               "growth_per_cycle": []} for j in range(layout["phase_count"])]
    for variable, digit in zip(layout["reference"]["variables"], digit_values):
        phase = phases[variable["phase"]]
        if phase["digits_most_first"] and phase["digits_most_first"][-1] == digit:
            phase["initial_lengths"][-1] += variable["initial_length"]
            phase["growth_per_cycle"][-1] += variable["growth"]
        else:
            phase["digits_most_first"].append(digit)
            phase["initial_lengths"].append(variable["initial_length"])
            phase["growth_per_cycle"].append(variable["growth"])

    def word(phase, parameter):
        return tuple(d for d, a, g in reversed(list(zip(
            phase["digits_most_first"], phase["initial_lengths"], phase["growth_per_cycle"])))
                     for _ in range(a + g * parameter))

    steps = []
    for j, phase in enumerate(phases):
        step = reverse_add(word(phase, 0), base)
        target = word(phases[(j + 1) % len(phases)], int(j + 1 == len(phases)))
        if step.result != target:
            raise AssertionError("solved digits fail independent scalar addition")
        steps.append(step)
    if any(steps[s["phase"]].carries[s["carry_index"]] != value
           for s, value in zip(layout["slots"], carries)):
        raise AssertionError("solved carries fail independent scalar replay")
    return phases, verify_affine_family(base, phases)


def solve_carry_layout(layout, base, *, max_nodes=20000):
    """Search all internal carries; distinguish a limit from infeasibility.

    A full unsuccessful search proves only impossibility of this layout at
    parameter zero. A successful candidate is separately certified over all
    parameters with exact polynomial identities and nonpalindrome checks.
    Search stops at the first finite feasible assignment, even if that
    candidate fails its universal certificate; other assignments may exist.
    """
    if isinstance(base, bool) or not isinstance(base, int) or base < 2:
        raise ValueError("base must be an integer at least two")
    if isinstance(max_nodes, bool) or not isinstance(max_nodes, int) or max_nodes < 1:
        raise ValueError("max_nodes must be a positive integer")
    expressions, intervals, congruences = _constraints(layout, base)
    count = len(layout["slots"])
    solution, nodes, limited = _boolean_search(count, intervals, congruences, max_nodes)
    status = ("finite_columns_feasible" if solution is not None else
              "node_limit_reached" if limited else "no_assignment_for_sampled_layout")
    result = {"base": base, "reference_base": layout["reference"]["reference_base"],
              "status": status, "parameters_used": [0], "closing_target_parameter": 1,
              "digit_unknown_count": len(expressions), "digit_matrix_rank": len(layout["pivots"]),
              "internal_carry_count": count, "dependency_count": len(layout["dependencies"]),
              "interval_constraint_count": len(intervals), "congruence_count": len(congruences),
              "max_nodes": max_nodes, "visited_nodes": nodes, "node_limit_reached": limited,
              "exhaustive_infeasibility": solution is None and not limited,
              "search_stops_at_first_feasible_assignment": True,
              "scope": "specified phase layout at parameter zero, with every internal carry variable",
              "all_parameter_family_verified": False}
    if solution is not None:
        digit_values = [sum(value * (1 if i == count else solution[i])
                            for i, value in expressions[j].items()) for j in range(len(expressions))]
        if any(x.denominator != 1 or not 0 <= x < base for x in digit_values):
            raise AssertionError("Boolean constraints failed to enforce integral digit bounds")
        digit_values = list(map(int, digit_values))
        phases, certificate = _candidate(layout, base, digit_values, solution)
        result.update(digit_values=digit_values, internal_carries=solution,
                      phases=phases, scalar_replay_verified=True, certificate=certificate,
                      all_parameter_family_verified=certificate["status"] == "verified_symbolic_family")
    return result
