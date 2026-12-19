"""Independently audit short absorption reduction and saved digit trajectories."""

from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.core_endpoints import endpoint_ladder
from lychrelf.normalized_core_search import normalized_step
from short_absorption_core_dynamics import digit_core_step, reduced_seed


def fixed_digits(value, base, width):
    result = []
    for _ in range(width):
        value, digit = divmod(value, base)
        result.append(digit)
    assert value == 0
    return result


def reference_step(digits, base):
    """Use the complement identity and two symmetric incremented additions."""
    complement = [base-1-digit for digit in digits]+[0]

    def incremented_add(word):
        result, carry = [], 1
        for low, high in zip(word, reversed(word)):
            total = low+high+carry
            result.append(total % base)
            carry = total//base
        return result, carry

    first, overflow = incremented_add(complement)
    if overflow:
        return "central_outside_width"
    second, overflow = incremented_add([base-1-digit for digit in first])
    if overflow:
        return "image_outside_width"
    padding = 0
    while len(second) >= 2 and second[0] == 0 and second[-1] == base-1:
        second = second[1:-1]
        padding += 1
    return second, padding


def scalar_and_formula_checks():
    scalar_checks = reduction_checks = reset_checks = 0
    for base in range(2, 11):
        for width in range(6):
            if base**width > 50000:
                continue
            for value in range(base**width):
                word = fixed_digits(value, base, width)
                scalar = normalized_step(value, base, width)
                expected = (fixed_digits(scalar[0], base, scalar[1]), scalar[2]) if not isinstance(scalar, str) else scalar
                assert digit_core_step(word, base) == reference_step(word, base) == expected
                scalar_checks += 1
    for base in range(4, 202, 2):
        q = base//2
        for variant in (0, 1):
            for parameter in range(base-variant):
                word = [q, parameter, parameter+variant, q-1+variant]
                answer = reference_step(word, base)
                if parameter >= q-variant:
                    digit = 2*parameter-base+1+2*variant
                    assert answer == (reduced_seed(base, digit), 1)
                elif not isinstance(answer, str):
                    assert answer[1] == 0 and answer[0][0] == base-1
                    assert reference_step(answer[0], base) == "image_outside_width"
                reduction_checks += 1
    for digit in range(3, 1001):
        base = 4*digit-2
        first = reference_step(reduced_seed(base, digit), base)
        assert first == ([2*digit-1, 2*digit+1, 2*digit+2, 2*digit-1], 0)
        assert reference_step(first[0], base) == (reduced_seed(base, 7), 1)
        reset_checks += 1
    return {"complete_scalar_word_comparisons": scalar_checks,
            "four_digit_absorption_formula_checks": reduction_checks,
            "Q_d_to_Q_7_reset_checks": reset_checks}


def trajectory_checks():
    with gzip.open(ROOT/"results/short_absorption_core_orbits.json.gz", "rt") as stream:
        result = json.load(stream)
    catalogue = ROOT/"results/outer_base_arithmetic_bases2_20000.json"
    assert hashlib.sha256(catalogue.read_bytes()).hexdigest() == result["outer_catalogue_sha256"]
    assert result["bases"] == [base for base in json.loads(catalogue.read_text())["bases_with_outer_shells"]
                               if base <= 2000]
    expected = {(base, digit) for base in result["bases"] for digit in endpoint_ladder(base) if digit % 2}
    assert len(result["rows"]) == len(expected)
    assert {(row["base"], row["last_digit"]) for row in result["rows"]} == expected
    assert dict(Counter(row["status"] for row in result["rows"])) == result["counts"]
    transitions = terminations = cycles = capped = 0
    for row in result["rows"]+result["targeted_followups"]:
        base = row["base"]
        word = reduced_seed(base, row["last_digit"])
        assert word[::-1] == row["seed_digits_most_first"]
        maximum_width, events = len(word), []
        cycle_history = []
        for index in range(row["steps_completed"]):
            if row["status"] == "normalized_cycle_found":
                cycle_history.append(tuple(word))
            answer = reference_step(word, base)
            assert not isinstance(answer, str), (base, row["last_digit"], index)
            word, padding = answer
            if padding:
                events.append({"step": index, "removed_pairs": padding, "output_width": len(word)})
            maximum_width = max(maximum_width, len(word))
            transitions += 1
        assert maximum_width == row["maximum_visited_width"]
        assert events == row["absorption_events"]
        if row["status"] == "normalized_cycle_found":
            assert len(cycle_history) == len(set(cycle_history))
            start = row["cycle_start"]
            assert tuple(word) == cycle_history[start]
            assert [list(reversed(item)) for item in cycle_history[start:]] == row["cycle_digits_most_first"]
            assert len(cycle_history)-start == row["primitive_core_period"]
            assert row["primitive_core_period"] == 2*row["shell_gain"]
            cycles += 1
        else:
            assert word[::-1] == row["terminal_digits_most_first"]
            if row["status"].startswith("unresolved_"):
                if row["status"] == "unresolved_step_limit":
                    assert row["steps_completed"] == row["max_steps"]
                if row["status"] == "unresolved_width_limit":
                    assert len(word) > row["max_width"]
                capped += 1
            else:
                assert reference_step(word, base) == row["status"]
                terminations += 1
    combined = {(row["base"], row["last_digit"]): row["status"] for row in result["rows"]}
    combined.update({(row["base"], row["last_digit"]): row["status"] for row in result["targeted_followups"]})
    unresolved_bases = {base for (base, _), status in combined.items() if status.startswith("unresolved_")}
    cycle_bases = {base for (base, _), status in combined.items() if status == "normalized_cycle_found"}
    return {"saved_seed_rows": len(result["rows"]), "targeted_followup_rows": len(result["targeted_followups"]),
            "independent_successful_transitions": transitions, "terminal_failures": terminations,
            "primitive_cycles_verified": cycles, "unresolved_prefixes_verified": capped,
            "combined_complete_base_sets": len(result["bases"])-len(unresolved_bases),
            "combined_no_short_absorption_cycle_bases": len(result["bases"])-len(unresolved_bases | cycle_bases),
            "combined_unresolved_base_count": len(unresolved_bases),
            "reference_method": "Complement the input, append a high zero, use incremented reverse-add, complement again, then incremented reverse-add; neither the production shifted columns nor its scalar reverse helper is used."}


def main():
    result = {"status": "short_absorption_core_audit_passed",
              "sources_sha256": {name: hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
                                 for name in ("results/short_absorption_core_orbits.json.gz",
                                              "results/short_absorption_core_orbits.json",
                                              "scripts/short_absorption_core_dynamics.py",
                                              "scripts/validate_short_absorption_cores.py")},
              "proof_document": "docs/short-absorption-core-dynamics.md",
              "scalar_and_formulas": scalar_and_formula_checks(),
              "saved_trajectories": trajectory_checks(),
              "scope": "The all-base reduction and reset identity are proved in the document. Finite comparisons validate their implementation; capped prefixes do not establish infinite survival."}
    (ROOT/"results/short_absorption_core_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
