"""Audit compressed plateaus with scalar F and certificate column equations."""

from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.one_digit_plateaus import (
    carry_polynomial_rhs, continuation_decision, plateau_step, pump_pairs, pump_word,
)
from validate_short_absorption_cores import fixed_digits, reference_step


def integer(word, base):
    value = 0
    for digit in reversed(word):
        value = value*base+digit
    return value


def scalar_checks():
    checks, all_critical, boundary_checks, populations = 0, 0, 0, []
    for base in range(3, 11):
        for width in range(6):
            if base**width > 50000:
                continue
            for value in range(base**width):
                word = fixed_digits(value, base, width)
                reverse = integer(word[::-1], base)
                h = value+reverse+1
                z = base*h
                z_digits = fixed_digits(z, base, width+2)
                raw = z+integer(z_digits[::-1], base)+1
                expected = fixed_digits(raw, base, width+2)
                result = plateau_step(word, base)
                assert list(result.output_digits) == expected
                assert reference_step([1]+word, base) == (expected, 0)
                assert result.continues == (h < base**width) == (expected[0] == 1)
                assert expected[0] == (1 if result.continues else 2)
                assert continuation_decision(word, base) == (result.continues, result.decisive_depth)
                if result.decisive_depth is None:
                    assert not result.continues
                    all_critical += 1
                if result.continues:
                    hword = fixed_digits(h, base, width)
                    next_value = h+integer(hword[::-1], base)
                    assert raw == base*next_value+1
                    if width >= 2 and result.decisive_depth == 0:
                        edge_sum = word[0]+word[-1]
                        c, d = result.first_carries[-2], result.second_carries[-2]
                        s = 2*edge_sum+1+c
                        assert expected[1] == s % base and expected[-1] == (s+d)//base
                        following_edge_sum = (s-(base-1)*(s//base) if s != base-1
                                              else base-1+d)
                        assert expected[1]+expected[-1] == following_edge_sum
                        boundary_checks += 1
                checks += 1
            populations.append({"base": base, "compressed_width": width, "all_words": base**width})
    return {"complete_last_one_word_comparisons": checks,
            "all_critical_exit_cases": all_critical,
            "carry_driven_boundary_updates": boundary_checks, "populations": populations}


def tuple_state(value):
    return tuple(tuple_state(item) for item in value) if isinstance(value, list) else value


def first_language_step(base, low, high, state):
    """Reconstruct the L1 transition from forward complemented addition columns.

No production mask transition, inverse sum routine, or L2 transition
is called by the certificate audit.
"""
    left, right, mask = state
    candidates = []
    for next_left in (0, 1):
        for next_right in (0, 1):
            pair_sum = low-left+base*next_left
            if not (0 <= pair_sum <= 2*base-2 and high == pair_sum+next_right-base*right):
                continue
            following = 0
            for first_left in (0, 1):
                for first_right in (0, 1):
                    if not mask & (1 << (2*first_left+first_right)):
                        continue
                    for inner_left in (0, 1):
                        for inner_right in (0, 1):
                            twice_input_sum = (2*(base-1)-first_left-inner_right
                                               +base*(inner_left+first_right)-pair_sum)
                            if twice_input_sum % 2:
                                continue
                            input_sum = twice_input_sum//2
                            t_low = input_sum+first_left-base*inner_left
                            t_high = input_sum+inner_right-base*first_right
                            if (0 <= input_sum <= 2*base-2 and 0 <= t_low < base
                                    and 0 <= t_high < base):
                                assert (base-1-t_low)+(base-1-t_high) == pair_sum
                                following |= 1 << (2*inner_left+inner_right)
            if following:
                candidates.append((next_left, next_right, following))
    assert len(candidates) <= 1
    return candidates[0] if candidates else None


def audit_path(base, pairs, path, center=None):
    states = [tuple_state(raw) for raw in path["raw_states"]]
    seconds = [tuple(pair) for pair in path["second_carries"]]
    witnesses = path["input_high_witnesses"]
    assert len(states) == len(seconds) == len(pairs)+1
    assert len(witnesses) == len(pairs)
    for index, (low, high) in enumerate(pairs):
        left, right = seconds[index]
        next_left, next_right = seconds[index+1]
        assert all(bit in (0, 1) for bit in (left, right, next_left, next_right))
        pair_sum = low-left+base*next_left
        assert 0 <= pair_sum <= 2*base-2 and high == pair_sum+next_right-base*right
        source, target, witness = states[index], states[index+1], witnesses[index]
        assert target is not None
        x, inner_left, inner_right, q_next = target
        assert 0 <= x < base and inner_left in (0, 1) and inner_right in (0, 1)
        if source is None:
            assert witness is None and q_next == (1, 0, 15)
            carry, z_low = divmod(x+base-1, base)
            assert carry == inner_left
            z_high = x+inner_right-1
        else:
            delayed, first_left, first_right, q = source
            assert isinstance(witness, int) and 0 <= witness < base
            assert first_language_step(base, delayed, witness, q) == q_next
            z_low = x+witness+first_left-base*inner_left
            z_high = x+witness+inner_right-base*first_right
        assert 0 <= z_low < base and 0 <= z_high < base and z_low+z_high == pair_sum
    if center is not None:
        delayed, left, right, q = states[-1]
        high = path["center_input_high"]
        assert 0 <= high < base
        next_q = first_language_step(base, delayed, high, q)
        assert next_q is not None and next_q[0] == next_q[1] and next_q[2] & 9
        middle = 2*high+left-base*right
        assert 0 <= middle < base and 2*middle+seconds[-1][0]-base*seconds[-1][1] == center
    return states, seconds


def certificate_checks():
    path = ROOT/"results/one_digit_plateau_certificates.json.gz"
    with gzip.open(path, "rt") as stream:
        certificates = json.load(stream)["certificates"]
    assert {row["base"] for row in certificates} == {14, 1634}
    results = []
    for row in certificates:
        base = row["base"]
        prefix, loop, endings = pump_pairs(base)
        anchor = tuple_state(row["anchor"])
        assert anchor == (1, 1, 0, (1, 1, 4))
        padding_count = len(row["padding"]["input_high_witnesses"])
        assert padding_count <= 3
        padding_states, padding_seconds = audit_path(base, [(0, base-1)]*padding_count, row["padding"])
        assert padding_states[0] is None and padding_seconds[0] == padding_seconds[-1] == (1, 0)
        prefix_states, prefix_seconds = audit_path(base, prefix, row["prefix"])
        assert prefix_states[0] == padding_states[-1] and prefix_states[-1] == anchor
        assert prefix_seconds[0] == (1, 0) and prefix_seconds[-1] == (0, 1)
        loop_states, loop_seconds = audit_path(base, loop, row["loop"])
        assert loop_states[0] == loop_states[-1] == anchor
        assert loop_seconds[0] == loop_seconds[-1] == (0, 1)
        for name, (pairs, center) in endings.items():
            states, seconds = audit_path(base, pairs, row["branches"][name], center)
            assert states[0] == anchor and seconds[0] == (0, 1)
        for repetitions in (0, 1, 2):
            stay, leave = [pump_word(base, repetitions, branch) for branch in ("stay", "exit")]
            boundary = base+3+2*(base+1)*repetitions
            assert len(stay) == len(leave) == 2*base+9+4*(base+1)*repetitions
            assert stay[:boundary] == leave[:boundary] and stay[-boundary:] == leave[-boundary:]
            assert stay[0] == stay[-1] == leave[0] == leave[-1] == 1
            for word, continues in ((stay, True), (leave, False)):
                output, removed = reference_step(word, base)
                assert removed == 0 and output[0] == (1 if continues else 2)
                assert continuation_decision(word[1:], base) == (continues, boundary-1)
        results.append({"base": base, "padding_pairs": padding_count,
                        "prefix_pairs": len(prefix), "closed_loop_pairs": len(loop),
                        "audited_raw_path_edges": padding_count+len(prefix)+len(loop)+2,
                        "accepting_centers": 2, "expanded_word_checks": 6})
    return {"certificates": results, "audit_method":
            "Concrete raw NFA paths checked by both forward addition-column equations; predecessor L1 masks reconstructed independently from complemented columns. A raw loop supports induction for every repetition count. Expanded words are extra finite checks only."}


def trajectory_checks():
    with gzip.open(ROOT/"results/one_digit_plateaus.json.gz", "rt") as stream:
        stored = json.load(stream)
    previous = ROOT/"results/short_absorption_core_orbits.json.gz"
    with gzip.open(previous, "rt") as stream:
        old_rows = json.load(stream)["targeted_followups"]
    old_1634 = next(row for row in old_rows if row["base"] == 1634)
    checks = identities = 0
    for row in stored["rows"]:
        base = row["base"]
        word, previous_carries = [1, 2, 0], [0]
        depths, columns, snapshots = Counter(), Counter(), {s["input_step"]: s for s in row["snapshots"]}
        first_carry = None
        local_identities = 0
        for step in range(row["maps_completed"]):
            expected = reference_step(word, base)
            result = plateau_step(word[1:], base)
            assert expected == (list(result.output_digits), 0)
            assert result.continues or step+1 == row["maps_completed"]
            key = str(result.decisive_depth) if result.decisive_depth is not None else "all_critical"
            depths[key] += 1
            columns["first_addition_carry_columns"] += sum(result.first_carries)
            columns["second_addition_carry_columns"] += sum(result.second_carries)
            if first_carry is None and (any(result.first_carries) or any(result.second_carries)):
                first_carry = step+1
            if step in snapshots:
                s = snapshots[step]
                assert s == {"input_step": step, "input_width": len(word),
                             "continues": result.continues, "decisive_depth": result.decisive_depth,
                             "first_carry_columns": sum(result.first_carries),
                             "second_carry_columns": sum(result.second_carries),
                             "output_low_digits": list(result.output_digits[:12]),
                             "output_high_digits": list(result.output_digits[-12:][::-1])}
                if result.continues:
                    assert carry_polynomial_rhs(word[1:], base, previous_carries, result) == list(result.output_digits[1:])
                    local_identities += 1
            word, previous_carries = list(result.output_digits), list(result.second_carries)
            checks += 1
        assert word[::-1] == row["terminal_digits_most_first"] and len(word) == row["terminal_width"]
        assert dict(depths) == row["decisive_depth_histogram"]
        assert dict(columns) == row["carry_column_counts"]
        assert first_carry == row["first_carry_output_step"]
        assert local_identities == row["coefficient_identity_checks"]
        assert row["status"] == ("unresolved_step_limit" if word[0] == 1 else "plateau_exit_last_digit_two")
        if base == 1634:
            assert row["maps_completed"] == old_1634["steps_completed"] == 8190
            assert row["terminal_digits_most_first"] == old_1634["terminal_digits_most_first"]
        identities += local_identities
    return {"independent_full_column_maps": checks, "coefficientwise_identity_checks": identities,
            "base1634_agrees_with_saved_8190_map_terminal_word": True}


def main():
    result = {"status": "one_digit_plateau_audit_passed",
              "proof_document": "docs/one-digit-plateaus.md",
              "source_sha256": {name: hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
                                for name in ("results/one_digit_plateaus.json.gz",
                                             "results/one_digit_plateau_certificates.json.gz")},
              "scalar_checks": scalar_checks(), "pumping_certificates": certificate_checks(),
              "saved_trajectories": trajectory_checks()}
    (ROOT/"results/one_digit_plateau_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({key: value for key, value in result.items() if key not in ("scalar_checks", "source_sha256")}))


if __name__ == "__main__":
    main()
