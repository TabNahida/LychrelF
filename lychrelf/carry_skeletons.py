"""Exact necessary linear constraints for transferring a fixed carry pattern.

A fixed phase layout and fixed binary carries turn each addition column
into a linear equation in the digit symbols and an unknown base. A finite
subset of columns can already force the original base. Such a result is
an obstruction to that specified layout and carries, not to other families.
"""

from fractions import Fraction

from .certificates import verify_affine_family
from .core import reverse_add


def _add(row, index, value):
    coefficient = row.get(index, Fraction(0)) + value
    if coefficient:
        row[index] = coefficient
    else:
        row.pop(index, None)


def _serialized(row):
    return [{"index": index, "coefficient": str(value)}
            for index, value in sorted(row.items())]


def analyze_carry_skeleton(base, phases, parameters=(0,), split_fixed_runs=True):
    """Find necessary base constraints, preserving specified column carries.

    The supplied affine family is first independently certified. Every
    constant digit position receives its own unknown by default; only
    positions in a growing run share one unknown. Disabling split_fixed_runs
    additionally preserves equality within each constant RLE run.

    Only the listed nonnegative parameters are used to derive constraints.
    A contradiction at one of them excludes an all-parameter transfer, so
    no inference from finitely many successful cases is involved. Feasibility
    of this necessary system would not prove an all-parameter family.
    """
    certificate = verify_affine_family(base, phases)
    if certificate["status"] != "verified_symbolic_family":
        raise ValueError("input must be a verified affine family")
    parameters = tuple(dict.fromkeys(parameters))
    if not parameters or any(isinstance(m, bool) or not isinstance(m, int) or m < 0
                             for m in parameters):
        raise ValueError("parameters must be nonempty nonnegative integers")
    if not isinstance(split_fixed_runs, bool):
        raise TypeError("split_fixed_runs must be boolean")
    variables, layouts = [], []
    for j, phase in enumerate(phases):
        layout = []
        for run, (digit, initial, growth) in enumerate(zip(
            phase["digits_most_first"], phase["initial_lengths"], phase["growth_per_cycle"]
        )):
            lengths = [(1, 0)] * initial if split_fixed_runs and not growth else [(initial, growth)]
            for offset, (a, g) in enumerate(lengths):
                index = len(variables)
                variables.append({"index": index, "phase": j, "run": run,
                                  "fixed_position_offset": offset,
                                  "reference_digit": digit, "initial_length": a,
                                  "growth": g})
                layout.append((index, a, g))
        layouts.append(layout)
    base_index = len(variables)
    constant_index = base_index + 1
    values = [v["reference_digit"] for v in variables] + [base, 1]

    def word(j, m):
        return [index for index, initial, growth in layouts[j]
                for _ in range(initial + growth * m)][::-1]

    equations, metadata = [], []
    for m in parameters:
        for j in range(len(phases)):
            x = word(j, m)
            successor_m = m + (j + 1 == len(phases))
            y = word((j + 1) % len(phases), successor_m)
            transition = reverse_add([values[v] for v in x], base)
            if transition.result != tuple(values[v] for v in y):
                raise AssertionError("reference certificate and digit arithmetic disagree")
            for i in range(len(x)):
                row = {}
                for index, coefficient in ((x[i], 1), (x[-1-i], 1), (y[i], -1),
                                           (base_index, -transition.carries[i+1]),
                                           (constant_index, transition.carries[i])):
                    _add(row, index, Fraction(coefficient))
                equations.append(row)
                metadata.append({"parameter": m, "phase": j, "column_low_first": i,
                                 "carry_in": transition.carries[i],
                                 "carry_out": transition.carries[i+1]})
            if transition.overflow:
                equations.append({y[-1]: Fraction(1), constant_index: Fraction(-1)})
                metadata.append({"parameter": m, "phase": j,
                                 "column_low_first": len(x), "overflow_digit": True})

    pivots, witnesses = {}, {}
    for number, equation in enumerate(equations):
        row, combination = dict(equation), {number: Fraction(1)}
        while row:
            column = min(row)
            if column in pivots:
                factor = row[column]
                for index, coefficient in pivots[column].items():
                    _add(row, index, -factor * coefficient)
                for index, coefficient in witnesses[column].items():
                    _add(combination, index, -factor * coefficient)
            else:
                factor = row[column]
                pivots[column] = {index: coefficient / factor for index, coefficient in row.items()}
                witnesses[column] = {index: coefficient / factor
                                     for index, coefficient in combination.items()}
                break
    if constant_index in pivots:
        raise AssertionError("reference solution cannot have inconsistent constraints")
    if any(sum(value * values[index] for index, value in row.items()) for row in equations):
        raise AssertionError("reference values do not solve their column equations")

    report = {"status": "necessary_system_analyzed", "reference_base": base,
              "reference_family_verified": True,
              "scope": "specified phase layout, parameter shift, and column carries only",
              "parameters_used": list(parameters), "split_fixed_runs": split_fixed_runs,
              "digit_unknown_count": base_index, "unknown_count_including_base": base_index + 1,
              "equation_count": len(equations), "rank": len(pivots),
              "free_dimension": base_index + 1 - len(pivots),
              "variables": variables,
              "equations": [{**meta, "terms": _serialized(row)}
                            for row, meta in zip(equations, metadata)],
              "base_variable_index": base_index, "constant_index": constant_index,
              "limitations": [
                  "Digit bounds and all unsampled parameter columns are not solved here.",
                  "A feasible necessary system does not certify a transferred family.",
                  "Changing carries, phase length, growing-run layout, or period is outside this obstruction.",
              ]}
    if base_index in pivots:
        relation = pivots[base_index]
        required = -relation.get(constant_index, Fraction(0))
        combination = witnesses[base_index]
        replay = {}
        for number, weight in combination.items():
            for index, coefficient in equations[number].items():
                _add(replay, index, weight * coefficient)
        if replay != relation or required != base:
            raise AssertionError("independent equation-combination replay failed")
        report.update(status="verified_fixed_carry_base_obstruction", required_base=str(required),
                      base_relation=_serialized(relation),
                      equation_combination=_serialized(combination),
                      equation_combination_replay_verified=True,
                      base_obstruction="Every solution of the preserved columns has base = required_base.")
    return report
