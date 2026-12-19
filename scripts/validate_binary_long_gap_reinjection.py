#!/usr/bin/env python3
"""Independent finite-language and whole-exterior proof of long-gap reinjection."""
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_output_language import (
    UNIVERSAL, add_columns, check_dfa_structure, digest, preserve,
    verify_image_stage, whole_middle, whole_step,
)
from scripts.validate_binary_backward_padding import verify_inverse_stage, verify_intersection
from scripts.validate_binary_flexible_returns import reference_walk, reversal
from scripts.validate_binary_recovery_image import membership

CHECKPOINT = "results/inverse_checkpoint_verification.json"
CHECKPOINT_SHA = "6dc3a139318a1b4435ace383c72c31e5fd853de2331c6a9cb2e06b928c7bc33c"
PREFIX = (("F", 0), ("F", 0), ("Z", 0), ("F", 0), ("F", 0),
          ("F", 1), ("Z", 0), ("F", 1), ("F", 1), ("F", 1),
          ("F", 1), ("F", 1), ("L", 1), ("F", 1), ("L", 1),
          ("F", 1), ("L", 1), ("F", 0), ("L", 1), ("P", 1))
CARRIES = [0]*7 + [1]*12 + [0]
BOUND_FILES = {
    "lychrelf/binary_long_gap_reinjection.py", "scripts/certify_binary_long_gap_reinjection.py",
    "scripts/validate_binary_long_gap_reinjection.py", "tests/test_binary_long_gap_reinjection.py",
    "docs/binary-long-gap-reinjection.md", CHECKPOINT,
    "lychrelf/binary_output_language.py", "lychrelf/binary_backward_padding.py",
    "lychrelf/binary_completed_returns.py", "lychrelf/binary_waiting_half_rate.py",
    "lychrelf/binary_reinjection_structure.py", "lychrelf/binary_zero_buffer.py",
    "scripts/validate_binary_output_language.py", "scripts/validate_binary_backward_padding.py",
    "scripts/validate_binary_flexible_returns.py", "scripts/validate_binary_recovery_image.py",
    "results/binary_waiting_half_rate_certificate.json.gz", "results/binary_waiting_half_rate_validation.json",
    "results/binary_backward_padding_certificate.json.gz", "results/binary_backward_padding_validation.json",
    "results/binary_recovery_image_certificate.json.gz", "results/binary_recovery_image_validation.json",
}


def complete_complement(dfa):
    sink = len(dfa["rows"])
    return {"rows": [[sink if target == -1 else target for target in row] for row in dfa["rows"]]
                    + [[sink]*7],
            "accepting": [q for q in range(sink + 1) if q not in dfa["accepting"]],
            "start": dfa["start"]}


def verify_contract(certificate):
    assert certificate["schema"] == "binary-long-gap-reinjection-v1"
    assert certificate["state_cap"] == 100000
    assert certificate["guard_bound_for_g_at_least_3"] == "p(initial waiting middle) + max(4, floor(g/2)+2)"
    assert certificate["small_gap_guard_bound"] == {
        "gaps": [0, 1, 2], "guards": 3, "uses_frozen_full_prefix_theorem": True}
    assert certificate["zero_stripped_output_width_increment_bound"] == 13
    assert certificate["next_prefix_guaranteed_from_wait_count"] == 16
    assert certificate["first_carry_failure_after_successful_prefix_excluded"] is True
    assert certificate["arbitrary_completed_return_exclusion_asserted"] is False
    assert certificate["infinite_completed_return_orbit_asserted"] is False
    assert certificate["palindrome_avoidance_assumed"] is False


def verify_p1_invariants(certificate):
    assert certificate["universal"] == UNIVERSAL
    normal = {"rows": [[-1, -1, 0, 1, -1, -1, 2], [1, 1, 1, 1, 2, 2, 2], [-1]*7],
              "accepting": [2], "start": 0}
    assert certificate["E_normal_language"] == normal
    check_dfa_structure(normal)
    stage = certificate["P1_image_stage"]
    assert (stage["operation"], stage["alpha"]) == ("P", 1)
    image_result = verify_image_stage(UNIVERSAL, stage)
    image = stage["automaton"]
    assert len(image["rows"]) == 7
    assert image["rows"][image["start"]][2] == image["start"]
    endpoint = verify_intersection(certificate["endpoint_empty_product"], image, complete_complement(normal))
    assert endpoint["states"] == 8
    stage = certificate["nonoverflow_domain_stage"]
    assert (stage["operation"], stage["alpha"]) == ("Z", 0)
    nonoverflow = verify_inverse_stage(UNIVERSAL, stage)
    first_failure = verify_intersection(certificate["first_carry_failure_empty_product"], image, stage["automaton"])
    assert first_failure["states"] == 1
    return {"image": image_result, "E_normal_complement_product": endpoint,
            "nonoverflow_preimage": nonoverflow, "first_carry_failure_product": first_failure,
            "E_padding_and_stripping_closure": True}


def verify_four_guard_suffix(certificate):
    target = {"rows": [[1, 4, 4, 4, 5, 5, 5], [2, 4, 4, 4, 5, 5, 5],
                       [3, 4, 4, 4, 5, 5, 5], [-1, 4, 4, 4, 5, 5, 5],
                       [4, 4, 4, 4, 5, 5, 5], [-1]*7], "accepting": [5], "start": 0}
    assert certificate["unsafe_four_guard_language"] == target
    check_dfa_structure(target)
    expected = [("F", 0), ("Z", 0), ("R", 1), ("L", 0)] + [("P", 1), ("L", 0)]*3 + [("P", 1)]
    stages = certificate["backward_stages"]
    assert [(stage["operation"], stage["alpha"]) for stage in stages] == expected
    results = []
    for phase, stage in enumerate(stages):
        assert stage["phase"] == phase
        results.append(verify_inverse_stage(target, stage))
        target = stage["automaton"]
    assert [row["reduced"] for row in results] == [6, 8, 14, 32, 51, 127, 165, 375, 617, 1029, 1]
    assert not target["accepting"]
    return results


def verify_ten_guard_prefix(saved):
    """Derive all relaxed boundary edges from ordinary full exterior blocks."""
    assert saved["radius"] == 10 and saved["initial_states"] == [[0, 0]]
    assert saved["every_central_carry_choice_accepted"] is True
    assert saved["carry_word"] == CARRIES
    radius, states, edge_count, summaries = 10, [(0, 0)], 0, []
    scale, modulus = 1 << radius, 1 << (radius + 7)
    walk = reference_walk(0)[:20]
    assert len(saved["stages"]) == len(walk) == len(PREFIX)
    for phase, (record, exterior, operation) in enumerate(zip(saved["stages"], walk, PREFIX)):
        source, target, expected_growth = exterior
        alpha = (source[0] + reversal(source[1], 7)) // 128
        assert operation[1] == alpha
        assert record["phase"] == phase and (record["operation"], record["alpha"]) == operation
        assert record["states"] == [list(state) for state in states]
        following, transitions, carries = set(), [], set()
        for index, (u, v) in enumerate(states):
            low_block, high_block = source[0] + 128*u, source[1]*scale + v
            low_sum = low_block + reversal(high_block, radius + 7)
            for central in (0, 1):
                high_sum = high_block + reversal(low_block, radius + 7) + central
                overflow = int(high_sum >= modulus)
                next_low = low_sum % modulus
                next_high = high_sum // (2 if overflow else 1)
                assert overflow == expected_growth
                assert (next_low % 128, next_high // scale) == target
                successor = next_low // 128, next_high % scale
                carry = high_sum // scale - source[1] - reversal(source[0], 7)
                assert carry == CARRIES[phase]
                following.add(successor)
                carries.add(carry)
                transitions.append((index, central, successor, carry))
        targets = sorted(following)
        index = {state: i for i, state in enumerate(targets)}
        expected_edges = [[q, c, index[state], h] for q, c, state, h in transitions]
        assert record["following_states"] == [list(state) for state in targets]
        assert record["transitions"] == expected_edges
        assert record["high_carries"] == sorted(carries)
        edge_count += len(expected_edges)
        summaries.append([len(states), len(targets)])
        states = targets
    assert [row[1] for row in summaries] == [1, 1, 2, 3, 4, 4, 6, 7, 9, 11, 11, 11, 16, 17, 24, 26, 42, 35, 56, 48]
    return {"radius": radius, "boundary_counts": summaries, "labeled_edges_checked": edge_count,
            "carry_word": CARRIES, "all_central_choices_succeed": True,
            "whole_exterior_arithmetic": True}


def zero_guards(value, width):
    bits = [(value >> i) & 1 for i in range(width)]
    depth = 0
    while 2*depth < width - 1 and bits[depth] == bits[-1-depth] == 0:
        depth += 1
    return depth


def replay(number, path):
    trace, carries, nonpalindromic = [], [], number != reversal(number, number.bit_length())
    for source, target, growth in path:
        width = number.bit_length()
        assert (number % 128, number >> (width - 7)) == source
        following = number + reversal(number, width)
        carries.append((following >> (width - 7)) - source[1] - reversal(source[0], 7))
        number, middle = whole_step(number, target, growth)
        trace.append(middle)
        nonpalindromic &= number != reversal(number, number.bit_length())
    return number, trace, carries, bool(nonpalindromic)


def verify_controls(certificate):
    controls = certificate["waiting_recovery_controls"]
    assert [(row["input"], row["gap"]) for row in controls] == [([20031, 15], 3), ([2563, 12], 3), ([1025, 11], 4)]
    waiting, recovery = reference_walk(1)[20:22], reference_walk(0)[20:]
    p_image = certificate["P1_image_stage"]["automaton"]
    additions = 0
    for row in controls:
        path = waiting*row["gap"] + recovery
        _, trace, _, _ = replay(whole_middle(*row["input"], 0, 95), path)
        assert row["result"] == {"output": trace[-1], "trace": trace}
        assert row["output_zero_guards"] == zero_guards(*trace[-1])
        assert row["P1_image"] is membership(p_image, *row["input"])
        additions += len(path)
    assert [row["output_zero_guards"] for row in controls] == [3, 4, 4]
    assert [row["P1_image"] for row in controls] == [False, True, True]
    assert [row["result"]["output"] for row in controls] == [[105264, 20], [6240, 17], [6240, 17]]
    for source, target in (([2, 11], [2563, 12]), ([0, 10], [1025, 11])):
        digits, carry = add_columns([(source[0] >> i) & 1 for i in range(source[1])], 1)
        assert carry == 0
        digits.append(1)
        assert [sum(bit << i for i, bit in enumerate(digits)), len(digits)] == target
    frozen = json.loads(gzip.decompress((ROOT / "results/binary_recovery_image_certificate.json.gz").read_bytes()))
    recovery_image = frozen["stages"][-1]["automaton"]
    sharpness = certificate["nine_guard_sharpness"]
    assert [row["input"] for row in sharpness] == [[512, 21], [32256, 25]]
    for row in sharpness:
        value, middle_width = row["input"]
        assert row["zero_guards"] == zero_guards(value, middle_width) == 9
        assert row["recovery_image_member"] is membership(recovery_image, value, middle_width)
        number, carries, failed = whole_middle(value, middle_width, 6, 96), [], None
        for phase, (source, target, growth) in enumerate(reference_walk(0)[:20]):
            width = number.bit_length()
            following = number + reversal(number, width)
            additions += 1
            carries.append((following >> (width - 7)) - source[1] - reversal(source[0], 7))
            new_width = following.bit_length()
            if new_width - width != growth or (following % 128, following >> (new_width - 7)) != target:
                failed = phase
                break
            number = following
        assert row["failure_phase"] == failed == 18
        assert row["carries"] == carries == [0]*7 + [1]*11 + [0]
    assert sharpness[1]["recovery_image_member"] is True
    row = certificate["long_gap_control"]
    assert row["input"] == [28047310848, 56] and row["gap"] == 16
    path = reference_walk(0)[:20] + waiting*16 + recovery
    number, trace, _, nonpalindromic = replay(whole_middle(*row["input"], 6, 96), path)
    assert row["output"] == trace[-1] == [123962119018779393257472, 88]
    assert row["output_zero_guards"] == zero_guards(*trace[-1]) == 11
    assert row["nonpalindromic"] is nonpalindromic is True
    _, _, next_carries, _ = replay(number, reference_walk(0)[:20])
    assert row["next_prefix_status"] == "prefix_complete"
    assert row["next_prefix_carries"] == next_carries == CARRIES
    additions += len(path) + 20
    return {"whole_integer_additions": additions, "unrestricted_three_wait_counterexample_guards": 3,
            "P1_image_three_and_four_wait_sharp_controls": True,
            "nine_guard_failure_phase": 18, "nine_guard_recovery_image_counterexample": True,
            "nonpalindromic_sixteen_wait_control": True, "next_prefix_completed": True}


def validate(certificate, check_hashes=True):
    verify_contract(certificate)
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT / CHECKPOINT).read_text()))
    assert preserved == 968
    assert set(certificate["source_hashes"]) == BOUND_FILES
    if check_hashes:
        for path, expected in certificate["source_hashes"].items():
            assert digest(path) == expected, path
    return {"status": "passed", "preserved_non_overview_bindings": preserved,
            "imports_new_producer_arithmetic": False,
            "P1_invariants": verify_p1_invariants(certificate),
            "four_guard_backward_equivalences": verify_four_guard_suffix(certificate),
            "ten_guard_prefix": verify_ten_guard_prefix(certificate["ten_guard_prefix"]),
            "finite_controls": verify_controls(certificate),
            "guard_bound_for_g_at_least_3": certificate["guard_bound_for_g_at_least_3"],
            "next_prefix_guaranteed_from_wait_count": 16,
            "zero_stripped_output_width_increment_bound": 13,
            "arbitrary_completed_return_exclusion_asserted": False,
            "infinite_completed_return_orbit_asserted": False}


def main():
    path = "results/binary_long_gap_reinjection_certificate.json.gz"
    result = validate(json.loads(gzip.decompress((ROOT / path).read_bytes())))
    result["certificate"] = path
    result["certificate_sha256"] = digest(path)
    (ROOT / "results/binary_long_gap_reinjection_validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
