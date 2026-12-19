"""Validate Boolean propagation and the exact variable-carry linear reduction.

Independent exhaustive Boolean oracles test the search kernel. Raw column
matrices and carry right-hand sides are reconstructed from the saved word
layouts. Exact row-combination checks and full rank modulo a proved prime
verify that elimination preserves every finite column equation.
"""

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import product
import json
from math import isqrt
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.carry_search import (
    _boolean_search, _constraints, _expressions,
    prepare_carry_layout, solve_carry_layout,
)
from lychrelf.certificates import verify_affine_family


def clean(row):
    return {i: x for i, x in row.items() if x}


def combination(weights, rows):
    result = defaultdict(Fraction)
    for index, weight in weights.items():
        for column, value in rows[index].items():
            result[column] += weight * value
    return clean(result)


def modular_rank(rows, prime=1000003):
    """A full modular rank proves full rational rank; all denominators invert."""
    assert all(prime % d for d in range(2, isqrt(prime) + 1))
    pivots = {}
    for original in rows:
        row = {}
        for i, coefficient in original.items():
            coefficient = Fraction(coefficient)
            assert coefficient.denominator % prime
            value = coefficient.numerator * pow(coefficient.denominator, -1, prime) % prime
            if value:
                row[i] = value
        while row:
            column = max(row)  # Different pivot order from the production elimination.
            if column not in pivots:
                inverse = pow(row[column], -1, prime)
                pivots[column] = {i: x * inverse % prime for i, x in row.items()}
                break
            multiplier = row[column]
            for i, value in pivots[column].items():
                row[i] = (row.get(i, 0) - multiplier * value) % prime
                if not row[i]:
                    del row[i]
    return len(pivots)


def holds(values, intervals, congruences):
    return (all(low <= sum(a * values[i] for i, a in terms.items()) <= high
                for terms, low, high in intervals)
            and all(sum(a * values[i] for i, a in terms.items()) % modulus == target
                    for terms, modulus, target in congruences))


def boolean_checks(cases, seed):
    rng = random.Random(seed)
    satisfying = 0
    limited_checks = 0
    for _ in range(cases):
        count = rng.randrange(10)
        intervals, congruences = [], []
        for _ in range(rng.randrange(8)):
            terms = {i: rng.randrange(-8, 9) for i in range(count) if rng.randrange(4)}
            low = rng.randrange(-15, 16)
            intervals.append((terms, low, low + rng.randrange(-1, 16)))
        for _ in range(rng.randrange(5)):
            modulus = rng.randrange(1, 12)
            terms = {i: rng.randrange(-8, 9) for i in range(count) if rng.randrange(4)}
            congruences.append((terms, modulus, rng.randrange(modulus)))
        oracle = next((values for values in product((0, 1), repeat=count)
                       if holds(values, intervals, congruences)), None)
        solution, _, limited = _boolean_search(count, intervals, congruences, 2**(count + 1))
        assert not limited
        assert (solution is not None) == (oracle is not None)
        if solution is not None:
            satisfying += 1
            assert holds(solution, intervals, congruences)
        for limit in (1, 2, 5):
            candidate, nodes, capped = _boolean_search(count, intervals, congruences, limit)
            assert nodes <= limit
            if candidate is not None:
                assert holds(candidate, intervals, congruences)
            elif not capped:
                assert oracle is None
            limited_checks += 1
    return {"exhaustive_oracle_cases": cases, "satisfiable_cases": satisfying,
            "limited_search_consistency_checks": limited_checks,
            "random_seed": seed, "maximum_boolean_variables": 9}


def reconstructed_columns(example, layout):
    """Rebuild the digit-only matrix from word positions, without saved equations."""
    phases = example["pattern"]["phases"]
    expected, layouts = [], []
    for j, phase in enumerate(phases):
        parts = []
        for run, (digit, initial, growth) in enumerate(zip(
                phase["digits_most_first"], phase["initial_lengths"], phase["growth_per_cycle"])):
            for offset in range(initial if growth == 0 else 1):
                a = 1 if growth == 0 else initial
                index = len(expected)
                expected.append({"index": index, "phase": j, "run": run,
                                 "fixed_position_offset": offset, "reference_digit": digit,
                                 "initial_length": a, "growth": growth})
                parts.append((index, a, growth))
        layouts.append(parts)
    assert expected == layout["reference"]["variables"]

    def word(j, m):
        return [i for i, a, g in layouts[j] for _ in range(a + g*m)][::-1]

    rows, metadata = [], []
    required_slots = []
    for j in range(len(phases)):
        x = word(j, 0)
        y = word((j+1) % len(phases), int(j+1 == len(phases)))
        assert len(y)-len(x) in (0, 1)
        required_slots.extend((j, i) for i in range(1, len(x)))
        for i in range(len(x)):
            row = defaultdict(Fraction)
            row[x[i]] += 1
            row[x[-1-i]] += 1
            row[y[i]] -= 1
            rows.append(clean(row))
            metadata.append((j, i, len(x), len(y), False))
        if len(y) > len(x):
            rows.append({y[-1]: Fraction(1)})
            metadata.append((j, len(x), len(x), len(y), True))
    assert required_slots == [(s["phase"], s["carry_index"]) for s in layout["slots"]]
    original = layout["reference"]["equations"]
    count = len(expected)
    assert len(rows) == len(original)
    for row, equation in zip(rows, original):
        saved = {t["index"]: Fraction(t["coefficient"]) for t in equation["terms"]
                 if t["index"] < count}
        assert row == saved
    return rows, metadata


def reconstructed_rhs(layout, metadata, base):
    positions = {(s["phase"], s["carry_index"]): i for i, s in enumerate(layout["slots"])}
    constant = len(positions)
    result = []
    for phase, i, source_width, target_width, overflow in metadata:
        if overflow:
            result.append({constant: Fraction(1)})
            continue
        row = defaultdict(Fraction)
        if i + 1 < source_width:
            row[positions[phase, i+1]] += base
        elif target_width > source_width:
            row[constant] += base
        if i:
            row[positions[phase, i]] -= 1
        result.append(clean(row))
    return result


def matrix_checks(examples, seed):
    rng = random.Random(seed)
    records = []
    binary_layout = None
    for example in examples:
        base = example["base"]
        layout = prepare_carry_layout(base, example["pattern"]["phases"])
        rows, metadata = reconstructed_columns(example, layout)
        transformations = []
        for column, weights in layout["weights"].items():
            assert combination(weights, rows) == layout["pivots"][column]
            transformations.append(weights)
        for weights in layout["dependencies"]:
            assert combination(weights, rows) == {}
            transformations.append(weights)
        # An invertible transformation of all original equations proves that
        # pivot equations plus dependencies retain the complete finite system.
        assert len(transformations) == len(rows)
        assert modular_rank(transformations) == len(rows)
        assert modular_rank(rows) == len(layout["pivots"])
        leading = {next(v["index"] for v in layout["reference"]["variables"] if v["phase"] == j)
                   for j in range(len(example["pattern"]["phases"]))}
        trials = 0
        targets = sorted({2, 3, 10, base})
        for proposed_base in targets:
            rhs = reconstructed_rhs(layout, metadata, proposed_base)
            digits, dependencies = _expressions(layout, proposed_base)
            for column, row in layout["pivots"].items():
                assert combination(row, digits) == combination(layout["weights"][column], rhs)
            assert dependencies == [combination(w, rhs) for w in layout["dependencies"]]
            computed, intervals, congruences = _constraints(layout, proposed_base)
            assert computed == digits
            count = len(layout["slots"])
            samples = [[rng.randrange(2) for _ in range(count)] for _ in range(32)]
            samples.append([slot["reference_value"] for slot in layout["slots"]])
            for sample in samples:
                extended = sample + [1]
                values = {i: sum(a * extended[j] for j, a in expr.items()) for i, expr in digits.items()}
                exact_columns = all(sum(a * values[i] for i, a in row.items())
                                    == sum(a * extended[i] for i, a in target.items())
                                    for row, target in zip(rows, rhs))
                valid_digits = all(value.denominator == 1 and (1 if i in leading else 0) <= value < proposed_base
                                   for i, value in values.items())
                assert holds(sample, intervals, congruences) == (exact_columns and valid_digits)
                trials += 1
            if proposed_base == base:
                original_digits = [v["reference_digit"] for v in layout["reference"]["variables"]]
                assert [values[i] for i in range(len(values))] == original_digits
                assert exact_columns and valid_digits
        records.append({"reference_base": base, "column_equations": len(rows),
                        "digit_matrix_rank": len(layout["pivots"]),
                        "invertible_equation_transformation_rank": len(rows),
                        "internal_carry_variables": len(layout["slots"]),
                        "rhs_bases_checked": targets,
                        "constraint_semantics_samples": trials})
        if base == 2:
            binary_layout = layout
    result = solve_carry_layout(binary_layout, 2, max_nodes=20000)
    assert result["all_parameter_family_verified"]
    assert verify_affine_family(2, result["phases"])["status"] == "verified_symbolic_family"
    limited = solve_carry_layout(binary_layout, 10, max_nodes=1)
    assert limited["status"] == "node_limit_reached" and not limited["exhaustive_infeasibility"]
    return records, result["visited_nodes"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=Path("results/known_examples.json"))
    parser.add_argument("--output", type=Path, default=Path("results/carry_search_validation.json"))
    parser.add_argument("--boolean-cases", type=int, default=2000)
    parser.add_argument("--seed", type=int, default=1962026)
    args = parser.parse_args()
    if args.boolean_cases < 1:
        parser.error("boolean-cases must be positive")
    examples = json.loads(args.input.read_text(encoding="utf-8"))["known_examples"]
    boolean = boolean_checks(args.boolean_cases, args.seed)
    matrices, binary_nodes = matrix_checks(examples, args.seed + 1)
    report = {
        "status": "carry_search_independent_validation_passed",
        "source": str(args.input),
        "boolean_oracle": boolean,
        "matrix_checks": matrices,
        "reference_binary_family_recertified": True,
        "reference_binary_solution_nodes": binary_nodes,
        "mathematical_review": [
            "Ordinary columns have digit RHS base*carry_out-carry_in; every internal carry is a Boolean variable.",
            "The final carry is fixed by the prescribed source and successor widths, not by a restriction on internal carry choices.",
            "Exact row identities and an invertible equation transformation establish equivalence of pivot equations plus dependencies to all sampled columns.",
            "Digit intervals enforce canonical leading digits; congruences impose integrality of every rational digit expression.",
            "Interval propagation uses necessary bounds; stale bounds only weaken pruning. The modular GCD condition is also necessary.",
            "Complete unsuccessful Boolean branching proves impossibility only for the specified parameter-zero layout and closing parameter-one target.",
        ],
        "limitations": [
            "This validation does not rerun or edit the concurrently generated base26_variable_carries search results.",
            "The solver returns the first finite feasible assignment; if its universal certificate fails, other finite feasible assignments remain unexamined.",
            "Node-limited searches are unresolved, and rank-deficient digit matrices are unsupported rather than infeasible.",
            "Different origins, layouts, phase widths, growth patterns, or periods are outside a finite-layout negative result.",
        ],
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": report["status"], "boolean_cases": args.boolean_cases,
                      "reference_layouts_checked": len(matrices),
                      "column_equations_checked": sum(r["column_equations"] for r in matrices)}))


if __name__ == "__main__":
    main()
