"""Systematically mutate the published base-11 and base-17 affine families.

Run from the repository root. Proposals are always sent through the exact
symbolic orbit explorer; finite fitting never authorizes a family claim.
The bounded mutation space is not a classification of all possible cores.
"""

import argparse
from collections import Counter, defaultdict
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.families import equivalence_witness
from lychrelf.certificates import verify_affine_family
from lychrelf.core import format_digits, int_from_digits, is_palindrome, reverse_add
from lychrelf.proofs import certify_seed
from lychrelf.symbolic_orbits import explore_affine_orbit


def split_phase(phase):
    parts = [[]]
    growing = []
    for digit, initial, growth in zip(phase["digits_most_first"],
                                      phase["initial_lengths"], phase["growth_per_cycle"]):
        if growth:
            growing.append((digit, initial, growth))
            parts.append([])
        else:
            parts[-1].extend([digit] * initial)
    if len(growing) != 2:
        raise ValueError("this probe expects exactly two variable runs")
    return parts, growing


def make_phase(parts, growing):
    runs = []
    for index, part in enumerate(parts):
        additions = [(digit, 1, 0) for digit in part]
        if index < len(growing):
            additions.append(growing[index])
        for digit, initial, growth in additions:
            if runs and runs[-1][0] == digit:
                previous = runs[-1]
                runs[-1] = (digit, initial + previous[1], growth + previous[2])
            else:
                runs.append((digit, initial, growth))
    return {"digits_most_first": [d for d, _, _ in runs],
            "initial_lengths": [u for _, u, _ in runs],
            "growth_per_cycle": [v for _, _, v in runs]}


def candidates(base, original, max_block_delete, max_initial, max_slope):
    parts, growing = split_phase(original)
    yield "reference", {}, original
    for block, part in enumerate(parts):
        for index, old in enumerate(part):
            for digit in range(base):
                if digit == old or (block == 0 and index == 0 and digit == 0):
                    continue
                changed = deepcopy(parts)
                changed[block][index] = digit
                yield "one_fixed_digit", {"block": block, "index": index,
                                          "old": old, "new": digit}, make_phase(changed, growing)
        for length in range(1, min(max_block_delete, len(part)) + 1):
            for index in range(len(part) - length + 1):
                changed = deepcopy(parts)
                del changed[block][index:index + length]
                yield "contiguous_fixed_deletion", {"block": block, "index": index,
                                                     "length": length}, make_phase(changed, growing)
    for left in range(len(parts[0])):
        for right in range(len(parts[2])):
            changed = deepcopy(parts)
            del changed[0][left]
            del changed[2][right]
            yield "paired_outer_deletion", {"left": left, "right": right}, make_phase(changed, growing)
    for left in range(len(parts[1])):
        for right in range(left + 1, len(parts[1])):
            changed = deepcopy(parts)
            del changed[1][right]
            del changed[1][left]
            yield "paired_core_deletion", {"left": left, "right": right}, make_phase(changed, growing)
    for left in range(1, max_initial + 1):
        for right in range(1, max_initial + 1):
            changed = [(growing[0][0], left, growing[0][2]),
                       (growing[1][0], right, growing[1][2])]
            yield "variable_initial_lengths", {"left": left, "right": right}, make_phase(parts, changed)
    for left in range(max_slope + 1):
        for right in range(max_slope + 1):
            if left == right == 0:
                continue
            changed = [(growing[0][0], growing[0][1], left),
                       (growing[1][0], growing[1][1], right)]
            yield "variable_growth_slopes", {"left": left, "right": right}, make_phase(parts, changed)


def reference_equivalence(base, reference, candidate):
    """Recognize simple parameter resampling as well as the original relation."""
    copies, remainder = divmod(len(candidate), len(reference))
    if remainder or copies < 1:
        return None
    expanded = []
    for index in range(len(candidate)):
        wrap, phase_index = divmod(index, len(reference))
        phase = reference[phase_index]
        expanded.append({
            "phase": index,
            "digits_most_first": list(phase["digits_most_first"]),
            "initial_lengths": [u + wrap * v for u, v in zip(
                phase["initial_lengths"], phase["growth_per_cycle"])],
            "growth_per_cycle": [copies * v for v in phase["growth_per_cycle"]],
        })
    witness = equivalence_witness(base, expanded, candidate)
    if witness is not None:
        witness["reference_cycles_per_candidate_cycle"] = copies
        witness["classification"] = ("same_affine_tail" if copies == 1
                                     else "resampling_of_same_affine_tail")
    return witness


def prove_boolean_preimages(reference, hits):
    """Check universal column bounds for every subset of eligible digit flips.

    A selected input flip changes a digit by +/- (b-1). If the first sum
    has one extra digit, the four signed neighboring-column corrections are
    antisymmetric. Uniform digit bounds make this a genuine digit expansion;
    the second reverse-and-add cancels every correction exactly. All indices
    here are affine functions of m, so domain validity is checked symbolically.
    """
    base = 17
    certificate = verify_affine_family(base, reference)
    assert certificate["status"] == "verified_symbolic_family"
    initial, successor = reference[:2]
    parts, growing = split_phase(initial)
    assert all(run[2] == 1 for run in growing)
    length = sum(initial["initial_lengths"])
    growth = sum(initial["growth_per_cycle"])
    assert sum(successor["initial_lengths"]) == length + 1
    assert sum(successor["growth_per_cycle"]) == growth
    assert (initial["digits_most_first"][0], initial["digits_most_first"][-1]) == (1, 16)
    assert (successor["digits_most_first"][0], successor["digits_most_first"][-1]) == (1, 0)
    flips = []
    for hit in hits:
        mutation, witness = hit["mutation"], hit["equivalence_to_reference"]
        if (hit["category"] == "one_fixed_digit" and hit["proposal"]["start_step"] == 2
                and abs(mutation["new"] - mutation["old"]) == base - 1
                and witness is not None and witness["rotation"] == 2
                and witness["parameter_shift"] == 0):
            block = mutation["block"]
            assert parts[block][mutation["index"]] == mutation["old"]
            assert {mutation["old"], mutation["new"]} == {0, base - 1}
            offset = (sum(len(part) for part in parts[:block])
                      + sum(run[1] for run in growing[:block]) + mutation["index"])
            slope = sum(run[2] for run in growing[:block])
            flips.append({**mutation, "most_first_position": {"constant": offset, "slope": slope},
                          "sign": 1 if mutation["new"] > mutation["old"] else -1})
    assert len(flips) == 17
    assert len({(flip["block"], flip["index"]) for flip in flips}) == len(flips)
    columns = defaultdict(lambda: [0] * len(flips))
    for flip_index, flip in enumerate(flips):
        a = flip["most_first_position"]["constant"]
        v = flip["most_first_position"]["slope"]
        sign = flip["sign"]
        for key, coefficient in (((a, v), -sign), ((a + 1, v), sign),
                                  ((length - 1 - a, growth - v), -sign),
                                  ((length - a, growth - v), sign)):
            columns[key][flip_index] += coefficient
    # No unequal affine positions may meet at a future nonnegative integer.
    # This condition is stronger than necessary, and keeps this proof simple.
    keys = list(columns)
    for i, (a, v) in enumerate(keys):
        for b, w in keys[i + 1:]:
            if v == w:
                continue
            root = Fraction(b - a, v - w)
            assert root < 0 or root.denominator != 1, (a, v, b, w, root)
    bounds = []
    least_runs = list(reversed(list(zip(successor["digits_most_first"],
                                       successor["initial_lengths"], successor["growth_per_cycle"]))))
    for (a, v), coefficients in sorted(columns.items()):
        assert 1 <= a <= length - 1 and 0 <= v <= growth  # Both endpoints remain fixed.
        lower_u = lower_v = 0
        for run_index, (digit, run_u, run_v) in enumerate(least_runs):
            upper_u, upper_v = lower_u + run_u, lower_v + run_v
            if lower_u <= a < upper_u:
                assert v >= lower_v and v <= upper_v
                minimum = digit + sum(min(0, c) for c in coefficients)
                maximum = digit + sum(max(0, c) for c in coefficients)
                assert 0 <= minimum <= maximum < base
                bounds.append({
                    "least_first_position": {"constant": a, "slope": v},
                    "baseline_digit": digit, "coefficients_by_flip": coefficients,
                    "minimum_digit_over_all_subsets": minimum,
                    "maximum_digit_over_all_subsets": maximum,
                    "baseline_run_least_first": run_index,
                    "distance_from_run_start": {"constant": a - lower_u, "slope": v - lower_v},
                    "distance_from_run_end": {"constant": upper_u - 1 - a, "slope": upper_v - v},
                })
                break
            lower_u, lower_v = upper_u, upper_v
        else:
            raise AssertionError("an affected column lies outside the first successor")
    # Coefficient vectors at reflected columns must be exact negatives.
    for (a, v), coefficients in columns.items():
        reflected = columns.get((length - a, growth - v), [0] * len(flips))
        assert coefficients == [-c for c in reflected]

    # Independent integer checks guard transcription and implementation errors;
    # the bounds and antisymmetry above prove all masks and every m >= 0.
    masks = [0, (1 << len(flips)) - 1, sum(1 << i for i in range(0, len(flips), 2))]
    masks.extend(1 << i for i in range(len(flips)))
    masks.extend(((1 << len(flips)) - 1) ^ (1 << i) for i in range(len(flips)))
    checks = 0
    alphabet = "0123456789ABCDEFG"
    def value(word):
        result = 0
        for digit in word:
            result = result * base + digit
        return result
    def reverse_integer(number):
        result = 0
        while number:
            number, digit = divmod(number, base)
            result = result * base + digit
        return result
    for parameter in (0, 1, 7):
        baseline = (parts[0] + [growing[0][0]] * (growing[0][1] + parameter)
                    + parts[1] + [growing[1][0]] * (growing[1][1] + parameter) + parts[2])
        baseline_sum = value(baseline) + value(baseline[::-1])
        target = baseline_sum + reverse_integer(baseline_sum)
        for mask in masks:
            word = list(baseline)
            for index, flip in enumerate(flips):
                if mask & (1 << index):
                    position = flip["most_first_position"]
                    word[position["constant"] + parameter * position["slope"]] = flip["new"]
            first = value(word) + value(word[::-1])
            assert first + reverse_integer(first) == target
            assert word != word[::-1]
            checks += 1
    return {
        "status": "verified_boolean_preimage_family", "base": base,
        "parameter": "integer m >= 0 and one independent Boolean choice per listed flip",
        "choice_count": len(flips), "templates_per_parameter": 1 << len(flips),
        "identity": "T_17^2(N_epsilon(m)) = T_17^2(N_reference(m))",
        "same_eventual_orbit_as_reference": True,
        "new_recurrent_family_claimed": False, "novelty_claimed": False,
        "reference_fixed_parts": ["".join(alphabet[d] for d in part) for part in parts],
        "reference_variable_runs": [list(run) for run in growing],
        "input_length": {"constant": length, "slope": growth},
        "first_successor_length": {"constant": length + 1, "slope": growth},
        "flips": flips, "column_bounds": bounds,
        "all_affected_columns_stay_in_their_baseline_run": True,
        "distinct_affine_columns_never_meet_at_nonnegative_integer_parameters": True,
        "correction_vectors_are_antisymmetric": True,
        "input_endpoints": [1, 16], "first_successor_endpoints": [1, 0],
        "reference_phases": reference, "reference_certificate": certificate,
        "finite_integer_regression_cases": checks,
        "finite_checks_are_the_universal_proof": False,
        "proof_document": "docs/known-family-mutations.md",
    }


def certify_small_parameter_boundaries(base, reference, hits, max_steps=100):
    """Connect finitely many small-parameter exceptions to a certified tail.

    Empty variable blocks and merging runs may prevent a single canonical
    affine representation at the boundary. These scalar certificates use
    exact complete prefixes instead of claiming that an empirical fit proves
    the missing parameter cases.
    """
    parts, growing = split_phase(reference[0])
    minimum = 2 if base == 11 else 3
    tail_phase = make_phase(parts, [(digit, minimum, slope) for digit, _, slope in growing])
    tail = explore_affine_orbit(base, tail_phase)
    assert tail["status"] == "verified_symbolic_orbit"
    target_phases = tail["proposal"]["phases"]
    target_first = target_phases[0]
    origin_length = sum(target_first["initial_lengths"])
    length_growth = sum(target_first["growth_per_cycle"])
    recipes = [("reference_fixed_parts", {}, parts, growing)]
    uniform_deletions = []
    for hit in hits:
        if hit["category"] == "paired_outer_deletion":
            deleted_parts, deleted_growth = split_phase(hit["initial_phase"])
            recipes.append(("paired_outer_deletion", hit["mutation"], deleted_parts, deleted_growth))
            shortened = make_phase(deleted_parts, [(digit, minimum, slope)
                                                   for digit, _, slope in deleted_growth])
            uniform = explore_affine_orbit(base, shortened)
            assert uniform["status"] == "verified_symbolic_orbit"
            assert uniform["proposal"]["start_step"] == 6
            entry = uniform["symbolic_phases"][6]
            for field in ("digits_most_first", "initial_lengths", "growth_per_cycle"):
                assert entry[field] == target_first[field]
            uniform_deletions.append({"mutation": hit["mutation"],
                                      "minimum_run_length": minimum,
                                      "symbolic_orbit_certificate": uniform})
    rows = []
    for category, mutation, fixed_parts, variable in recipes:
        for count in range(minimum):
            word = (fixed_parts[0] + [variable[0][0]] * count + fixed_parts[1]
                    + [variable[1][0]] * count + fixed_parts[2])
            digits = tuple(word[::-1])
            seed = int_from_digits(digits, base)
            row = {"category": category, "mutation": mutation,
                   "variable_run_length": count, "initial_digit_count": len(word),
                   "seed_decimal": seed, "seed_numeral": format_digits(digits, base),
                   "status": "unresolved_within_finite_entry_search", "max_steps": max_steps}
            prefix = []
            for step in range(max_steps + 1):
                prefix.append(format_digits(digits, base))
                if is_palindrome(digits):
                    row.update(status="palindrome_reached", palindrome_at_step=step)
                    break
                parameter, remainder = divmod(len(digits) - origin_length, length_growth)
                if parameter >= 0 and remainder == 0:
                    expected = tuple(d for d, u, v in zip(
                        target_first["digits_most_first"], target_first["initial_lengths"],
                        target_first["growth_per_cycle"])
                        for _ in range(u + parameter * v))[::-1]
                    if digits == expected:
                        shifted = []
                        for phase in target_phases:
                            new_phase = deepcopy(phase)
                            new_phase["initial_lengths"] = [u + parameter * v for u, v in zip(
                                phase["initial_lengths"], phase["growth_per_cycle"])]
                            shifted.append(new_phase)
                        proposal = {"start_step": step, "period": len(shifted), "phases": shifted}
                        certificate = certify_seed(seed, base, proposal)
                        assert certificate["status"] == "proved_by_symbolic_family"
                        row.update(status=certificate["status"], entry_step=step,
                                   entry_variable_run_length=minimum + parameter,
                                   proposal=proposal, certificate=certificate, exact_prefix=prefix)
                        break
                if step < max_steps:
                    digits = reverse_add(digits, base).result
            rows.append(row)
    return {"base": base, "status": "exact_seed_prefix_boundary_checks",
            "scope": "Specified scalar boundary seeds and separately listed uniform symbolic tails; no minimality claim.",
            "minimum_canonical_reference_run_length": minimum,
            "reference_tail_certificate": tail,
            "uniform_deletion_families": uniform_deletions, "rows": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bases", type=int, nargs="+", default=[11, 17], choices=[11, 17])
    parser.add_argument("--max-steps", type=int, default=24)
    parser.add_argument("--max-block-delete", type=int, default=12)
    parser.add_argument("--max-initial", type=int, default=8)
    parser.add_argument("--max-slope", type=int, default=3)
    parser.add_argument("--output", type=Path, default=Path("results/known_mutations.json"))
    args = parser.parse_args()
    rows = json.loads(Path("results/known_examples.json").read_text())["known_examples"]
    sources = {row["base"]: row for row in rows}
    result = {"status": "bounded_exact_symbolic_mutation_search", "configuration": vars(args).copy(),
              "scope": "Mutations of published reference templates, not a classification or novelty claim.",
              "bases": []}
    result["configuration"]["output"] = str(args.output)
    started = time.monotonic()
    for base in args.bases:
        original = sources[base]["pattern"]["phases"][0]
        reference = sources[base]["pattern"]["phases"]
        counts, reasons, hit_counts = Counter(), Counter(), Counter()
        report = {"base": base, "reference_source": sources[base]["source"],
                  "reference_digit_count": sum(original["initial_lengths"]), "hits": []}
        seen = set()
        for category, mutation, phase in candidates(base, original, args.max_block_delete,
                                                    args.max_initial, args.max_slope):
            signature = tuple(tuple(phase[field]) for field in
                              ("digits_most_first", "initial_lengths", "growth_per_cycle"))
            if signature in seen:
                continue
            seen.add(signature)
            counts[category] += 1
            outcome = explore_affine_orbit(base, phase, max_steps=args.max_steps)
            if outcome["status"] != "verified_symbolic_orbit":
                reasons[outcome["reason"]] += 1
                continue
            hit_counts[category] += 1
            witness = reference_equivalence(base, reference, outcome["proposal"]["phases"])
            report["hits"].append({
                "category": category, "mutation": mutation, "initial_phase": phase,
                "initial_digit_count": sum(phase["initial_lengths"]),
                "symbolic_status": outcome["status"], "proposal": outcome["proposal"],
                "parameter_stride": outcome["parameter_stride"],
                "equivalence_to_reference": witness,
                "steps_verified": outcome["steps_verified"],
            })
        report.update(candidate_counts=dict(counts), rejection_counts=dict(reasons),
                      hit_counts=dict(hit_counts), candidate_count=sum(counts.values()),
                      hit_count=sum(hit_counts.values()))
        result["bases"].append(report)
        boundary_proof = certify_small_parameter_boundaries(base, reference, report["hits"])
        boundary_path = args.output.with_name(args.output.stem + f"_base{base}_boundaries.json")
        boundary_path.parent.mkdir(parents=True, exist_ok=True)
        boundary_path.write_text(json.dumps(boundary_proof, indent=2) + "\n")
        report["small_parameter_boundary_checks"] = str(boundary_path)
        if base == 17:
            subset_proof = prove_boolean_preimages(reference, report["hits"])
            subset_path = args.output.with_name(args.output.stem + "_base17_boolean.json")
            subset_path.parent.mkdir(parents=True, exist_ok=True)
            subset_path.write_text(json.dumps(subset_proof, indent=2) + "\n")
            report["boolean_preimage_certificate"] = str(subset_path)
        print(json.dumps({"base": base, "candidates": report["candidate_count"],
                          "hits": report["hit_count"], "hit_counts": dict(hit_counts),
                          "not_reference_equivalent": sum(h["equivalence_to_reference"] is None
                                                          for h in report["hits"])}), flush=True)
    result["elapsed_seconds"] = time.monotonic() - started
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"Saved {args.output}", flush=True)


if __name__ == "__main__":
    main()
