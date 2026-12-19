"""Classify outer-shell bases using powers of -2 modulo 2*b+7.

The arithmetic criterion and the independent scalar backward recurrence are
proved in docs/outer-base-arithmetic.md. These classify the stated outer
equations at every width; they do not prove existence of a compatible core.
"""

import argparse
from collections import defaultdict
import itertools
import json
from pathlib import Path

from outer_carry_automaton import analyze_base, transitions


def arithmetic_criterion(base):
    """Return the exact group criterion without constructing a carry graph."""
    if isinstance(base, bool) or not isinstance(base, int) or base < 2:
        raise ValueError("base must be an integer at least two")
    report = {"base": base, "outer_shell_exists": False}
    if base % 2:
        report["reason"] = "odd_base_obstruction"
        return report
    modulus = 2 * base + 7
    residue = 1
    exponent = 0
    log_three = None
    log_minus_one = None
    while True:
        if residue == 3:
            log_three = exponent
        if residue == modulus - 1:
            log_minus_one = exponent
        residue = -2 * residue % modulus
        exponent += 1
        if residue == 1:
            break
        assert exponent < modulus
    report.update({"modulus": modulus, "order_minus_two": exponent,
                   "log_three": log_three, "log_minus_one": log_minus_one})
    if log_three is None:
        report["reason"] = "three_absent_from_subgroup"
    elif log_minus_one is not None and log_three <= log_minus_one:
        report["reason"] = "forbidden_boundary_precedes_target"
    else:
        report.update({"outer_shell_exists": True,
                       "minimum_prefix_width": exponent - log_three,
                       "reason": "arithmetic_criterion_satisfied"})
    return report


def scalar_criterion(base, retain_path=False):
    """Follow the exact scalar predecessor orbit, with boundary stopping."""
    if base % 2:
        return {"outer_shell_exists": False, "reason": "odd_base_obstruction"}
    if base == 2:
        return {"outer_shell_exists": True, "minimum_prefix_width": 2,
                "shortest_U_digits": [1, 0], "reason": "binary_initial_acceptance"}
    half = base // 2
    value = half - 1
    seen = set()
    path = []
    result = {"outer_shell_exists": False}
    while True:
        if value in seen:
            result["reason"] = "repeated_scalar_state"
            break
        seen.add(value)
        path.append(value)
        if value == 2 * base - 2:
            result.update({"outer_shell_exists": True,
                           "minimum_prefix_width": len(path) + 2,
                           "reason": "initial_transition_reached"})
            # The exact state, unlike its scalar encoding, retains the U digit.
            state = (half // 2, 0, 1 - half % 2, -1)
            backward = []
            for position, encoded in enumerate(path):
                digit, doubled, carry, signed = state
                assert signed == doubled - 1
                assert 2 * digit + 4 * doubled - carry == encoded
                backward.append(state)
                if position + 1 < len(path):
                    state = (half * (1 + carry) - doubled - (digit + 1) // 2,
                             carry, 1 - digit % 2, carry - 1)
            result["shortest_U_digits"] = ([1]
                + [state[0] for state in reversed(backward)] + [half - 1])
            break
        if value == 0 or not 0 <= value <= 2 * base:
            result["reason"] = {
                -1: "exceptional_branch_returns_to_accepting_cycle",
                0: "dead_zero_state",
                2 * base + 1: "dead_upper_state",
                2 * base + 2: "returns_to_accepting_cycle",
            }[value]
            break
        value = (2 * base - 2 - value + (2 * base + 7) * (value % 2)) // 2
    result["scalar_states_visited"] = len(path)
    result["terminal_scalar"] = value
    if retain_path:
        result["scalar_path"] = path
    return result


def reverse_width(value, base, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = result * base + digit
    assert value == 0
    return result


def verify_original_equations(base, digits):
    """Check the original four equations with integer arithmetic only."""
    width = len(digits)
    u = 0
    for digit in digits:
        assert 0 <= digit < base
        u = base * u + digit
    large = base ** width
    small = base ** (width - 1)
    p = large + small - 1 - u
    reversed_v, remainder = divmod(p - u - 1, base)
    assert remainder == 0 and 0 <= reversed_v < small
    v = reverse_width(reversed_v, base, width - 1)
    t = v + reverse_width(u, base, width)
    assert small <= u < large and small <= p < large
    assert 0 <= v < small and 0 <= t < large
    assert p == u + 1 + base * reverse_width(v, base, width - 1)
    assert t == v + reverse_width(u, base, width)
    assert p + reverse_width(t, base, width) + 1 == base * (u + 1)
    assert reverse_width(p, base, width) + reverse_width(u, base, width) == large
    return (u, v, p, t)


def explicit_family_word(parameter):
    """Construct the closed digit formula for b = 3*2**(2*m-1)-4."""
    if parameter == 1:
        return [1, 0]
    base = 3 * 2 ** (2 * parameter - 1) - 4
    digits = [0] * (2 * parameter)
    digits[0] = 1
    digits[-1] = base // 2 - 1
    for index in range(parameter - 1):
        digits[2 * index + 1] = base - 3 * 4 ** index
    for index in range(1, parameter):
        digits[2 * index] = 3 * 2 ** (2 * index - 1) - 1
    return digits


def predicted_predecessors(base, state):
    """The proved classification on the entire relevant backward state set."""
    half = base // 2
    digit, doubled, carry, signed = state
    g = digit + signed + 1
    if 1 <= g <= base - 1:
        assert doubled in (0, 1)
        return {((base - doubled - g) // 2 + half * carry,
                 carry, 1 - (doubled + g) % 2, carry - 1)}
    zero = (0, 0, 0, -1)
    exceptional = (0, 0, 1, -1)
    if state == zero or state == (base - 1, 1, 1, 0):
        return set()
    if state == exceptional:
        return {exceptional, (half, 1, 1, -1)}
    if state == (base - 1, 1, 0, 0):
        return {(half - 1, 0, 0, 0), state}
    raise AssertionError("state outside the proved predecessor classification")


def validate_predecessors(maximum_base):
    comparisons = 0
    for base in range(2, maximum_base + 1, 2):
        reverse = defaultdict(set)
        for source in itertools.product(range(base), range(3), range(2), (-1, 0, 1)):
            for edge in transitions(base, source):
                reverse[edge["target"]].add(source)
        relevant = {(a, e, d, e - 1)
                    for a, e, d in itertools.product(range(base), (0, 1), (0, 1))}
        relevant.update({(base // 2 - 1, 0, 0, 0), (base // 2, 1, 1, -1)})
        for state in relevant:
            assert reverse[state] == predicted_predecessors(base, state), (base, state)
            comparisons += 1
    return comparisons


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-base", type=int, default=2000)
    parser.add_argument("--automaton-max-base", type=int, default=500)
    parser.add_argument("--predecessor-max-base", type=int, default=64)
    parser.add_argument("--family-max-m", type=int, default=8)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if (args.max_base < 2 or not 2 <= args.automaton_max_base <= args.max_base
            or args.predecessor_max_base < 2 or args.family_max_m < 1):
        parser.error("require valid base ranges and a positive family limit")
    rows = []
    graph_checks = 0
    equation_checks = 0
    successful = []
    for base in range(2, args.max_base + 1):
        arithmetic = arithmetic_criterion(base)
        scalar = scalar_criterion(base, retain_path=base <= 36)
        assert arithmetic["outer_shell_exists"] == scalar["outer_shell_exists"], base
        if scalar["outer_shell_exists"]:
            assert arithmetic["minimum_prefix_width"] == scalar["minimum_prefix_width"]
            successful.append(base)
        if base <= args.automaton_max_base:
            graph = analyze_base(base)
            assert bool(graph["accepting_states"]) == arithmetic["outer_shell_exists"], base
            if scalar["outer_shell_exists"]:
                digits = scalar["shortest_U_digits"]
                assert graph["shortest_U_digits"] == digits
                assert graph["complete_language"]["U_min_digits"] == digits
                for padding in (0, 1, 7):
                    verify_original_equations(base, digits + [base - 1] * padding)
                    equation_checks += 1
            graph_checks += 1
        row = dict(arithmetic)
        row["scalar_reason"] = scalar["reason"]
        if "scalar_states_visited" in scalar:
            row["scalar_states_visited"] = scalar["scalar_states_visited"]
            row["terminal_scalar"] = scalar["terminal_scalar"]
        if base <= 36:
            if "scalar_path" in scalar:
                row["scalar_path"] = scalar["scalar_path"]
            if scalar["outer_shell_exists"]:
                row["shortest_U_digits"] = scalar["shortest_U_digits"]
        rows.append(row)
    family = []
    for parameter in range(1, args.family_max_m + 1):
        base = 3 * 2 ** (2 * parameter - 1) - 4
        scalar = scalar_criterion(base, retain_path=True)
        assert scalar["outer_shell_exists"]
        assert scalar["minimum_prefix_width"] == 2 * parameter
        assert scalar["shortest_U_digits"] == explicit_family_word(parameter)
        for padding in (0, 1, 7):
            verify_original_equations(base, scalar["shortest_U_digits"] + [base - 1] * padding)
            equation_checks += 1
        family.append({"m": parameter, "base": base, **scalar})
    predecessor_checks = validate_predecessors(args.predecessor_max_base)
    report = {
        "status": "arithmetic_outer_base_criterion_validated",
        "proof_document": "docs/outer-base-arithmetic.md",
        "scope": "The specified outer equations at every width; compatible cores remain separate.",
        "novelty_claimed": False,
        "maximum_base": args.max_base,
        "bases_with_outer_shells": successful,
        "successful_base_count": len(successful),
        "arithmetic_scalar_comparisons": len(rows),
        "complete_forward_graph_comparisons": graph_checks,
        "complete_forward_graph_maximum_base": args.automaton_max_base,
        "predecessor_set_comparisons": predecessor_checks,
        "predecessor_maximum_base": args.predecessor_max_base,
        "original_equation_checks_including_padding": equation_checks,
        "closed_digit_formula_checks": args.family_max_m,
        "infinite_family": {"base_formula": "b = 3 * 2**(2*m - 1) - 4, m >= 1",
                            "minimum_width_formula": "a = 2*m", "examples": family},
        "rows": rows,
    }
    encoded = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded, encoding="utf-8")
        print(json.dumps({key: value for key, value in report.items()
                          if key not in ("rows", "infinite_family", "bases_with_outer_shells")}))
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
