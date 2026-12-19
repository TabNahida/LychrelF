#!/usr/bin/env python3
"""Independent actual-integer audit of waiting loops and middle padding.

No lychrelf implementation is imported. All loop outcomes and all bounded
classification paths are reconstructed from full ordinary reverse-add.
"""

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def word(value, width):
    assert 0 <= value < 1 << width
    return format(value, "0{}b".format(width)) if width else ""


def reversal(value, width):
    digits = word(value, width)
    return int(digits[::-1], 2) if digits else 0


def integer_step(number):
    return number + int(bin(number)[:1:-1], 2)


def integer_pair(middle, width, exterior=3):
    block, modulus = 1 << exterior, 1 << width
    number = (3 * block // 4 - 1) * block * modulus + middle * block
    first = integer_step(number)
    first_high = first >> (first.bit_length() - exterior)
    if first_high != 3 * block // 4:
        assert first_high == 3 * block // 4 - 1
        return {"kind": "first_carry_failure"}
    first_middle = (first // block) % modulus
    second = integer_step(first)
    high = second >> (second.bit_length() - exterior)
    assert high in (3 * block // 4 - 1, 3 * block // 4)
    second_sum = ((first % (block * modulus))
                  + (reversal(first, first.bit_length()) % (block * modulus))) // block
    return {"kind": "loop" if high == 3 * block // 4 - 1 else "reset",
            "first_middle": first_middle, "second_sum": second_sum,
            "middle": (second // block) % (2 * modulus), "middle_width": width + 1}


def strip_padding(middle, width):
    digits = word(middle, width)
    removed = 0
    while len(digits) >= 2 and digits[0] == "1" and digits[-1] == "0":
        digits = digits[1:-1]
        removed += 1
    return int(digits, 2) if digits else 0, len(digits), removed


def pad(middle, width, count):
    digits = "1" * count + word(middle, width) + "0" * count
    return int(digits, 2) if digits else 0, len(digits)


def direct_reset_recovery(middle, width, padding, exterior):
    middle, width = pad(middle, width, padding)
    block, modulus = 1 << exterior, 1 << width
    number = (3 * block // 4 - 1) * block * modulus + middle * block
    numbers = [number]
    for _ in range(4):
        numbers.append(integer_step(numbers[-1]))
    states, carries = [], []
    for index, value in enumerate(numbers):
        length = value.bit_length()
        m = length - 2 * exterior
        states.append((value % block, value >> (length - exterior),
                       (value // block) % (1 << m), m))
        if index:
            previous = numbers[index - 1]
            boundary = previous.bit_length() - exterior
            before_low, before_high, _, _ = states[index - 1]
            carries.append((value >> boundary) - before_high - reversal(before_low, exterior))
    assert [state[:2] for state in states] == [
        (0, 3 * block // 4 - 1), (block - 3, 3 * block // 4),
        (0, 3 * block // 4), (3, 3 * block // 4), (6, 3 * block // 4)]
    return {"reset_middle": states[2][2], "reset_width": states[2][3],
            "first_recovery_middle": states[3][2], "final_middle": states[4][2],
            "final_width": states[4][3], "recovery_high_carries": carries[2:],
            "prescribed_zero_carry_recovery": carries[3] == 0,
            "recovery_palindrome": numbers[3] == reversal(numbers[3], numbers[3].bit_length())}


def check_padding_and_conjugacy():
    padded_cases = reset_cases = core_cases = 0
    for width in range(11):
        modulus = 1 << width
        for middle in range(modulus):
            result = integer_pair(middle, width)
            for count in (1, 2, 5):
                padded, padded_width = pad(middle, width, count)
                enlarged = integer_pair(padded, padded_width)
                assert enlarged["kind"] == result["kind"]
                if result["kind"] == "loop":
                    expected = pad(result["middle"], result["middle_width"], count)
                    assert (enlarged["middle"], enlarged["middle_width"]) == expected
                elif result["kind"] == "reset":
                    assert enlarged["middle"] == result["middle"] << count
                    assert enlarged["middle_width"] == result["middle_width"] + 2 * count
                padded_cases += 1
            if result["kind"] == "reset":
                reset_middle, n = result["middle"], result["middle_width"]
                assert width >= 2 and reset_middle < 1 << (width - 1) and reset_middle % 2 == 0
                first = reset_middle + reversal(reset_middle, n)
                assert first < 1 << n
                total = first + reversal(first, n)
                for count in (0, 1, 2):
                    actual = direct_reset_recovery(middle, width, count, 3)
                    assert actual["first_recovery_middle"] == first << count
                    assert actual["final_middle"] == total << count
                    assert actual["recovery_high_carries"] == [0, total >> (n + count)]
                    if count:
                        assert actual["prescribed_zero_carry_recovery"]
                    assert actual["recovery_palindrome"] == (first == reversal(first, n))
                    reset_cases += 1
            if width and middle >= modulus // 2:
                ell, base = width - 1, modulus // 2
                core = middle - base
                intermediate = core + 2 * reversal(core, ell) + 1 - base
                if intermediate < 0:
                    assert result["kind"] == "first_carry_failure"
                else:
                    core_image = intermediate + reversal(intermediate, ell + 1) + 1
                    if core_image < 2 * base:
                        assert result["kind"] == "loop" and result["middle"] == 2 * base + core_image
                    else:
                        assert result["kind"] == "reset" and result["middle"] == core_image - 2 * base
                core_cases += 1
    return padded_cases, reset_cases, core_cases


def check_classification(saved):
    assert (saved["maximum_initial_width"], saved["maximum_maps"], saved["maximum_visited_width"]) == (12, 64, 64)
    cycles = [tuple(tuple(state) for state in cycle) for cycle in saved["cycles"]]
    assert cycles == sorted(set(cycles))
    totals = {kind: 0 for kind in ("first_carry_failure", "reset", "cycle", "cap_incomplete")}
    expected_inputs = [(middle, width) for width in range(13) for middle in range(1 << width)]
    assert [(row["initial"], row["initial_width"]) for row in saved["outcomes"]] == expected_inputs
    maximum_steps, maximum_width = 0, 0
    actual_pair_evaluations = 0
    for row in saved["outcomes"]:
        value, width, removed = strip_padding(row["initial"], row["initial_width"])
        assert removed == row["initial_padding"]
        visited, path, absorptions = {}, [], []
        steps, maximum = 0, width
        while (value, width) not in visited:
            assert steps < 64 and width <= 64
            visited[value, width] = len(path)
            path.append((value, width))
            pair = integer_pair(value, width)
            actual_pair_evaluations += 1
            if pair["kind"] != "loop":
                status, cycle_index = pair["kind"], None
                break
            value, width, absorption = strip_padding(pair["middle"], pair["middle_width"])
            absorptions.append(absorption)
            steps += 1
            maximum = max(maximum, width)
        else:
            start = visited[value, width]
            entries = tuple(path[start:])
            canonical = min(entries[index:] + entries[:index] for index in range(len(entries)))
            cycle_index = cycles.index(canonical)
            assert len(canonical) == 2 * sum(absorptions[start:])
            status = "cycle"
        assert row["status"] == status and row["cycle_index"] == cycle_index
        assert row["completed_loops"] == steps
        assert row["terminal"] == [value, width]
        assert row["maximum_normalized_width"] == maximum
        totals[status] += 1
        maximum_steps, maximum_width = max(maximum_steps, steps), max(maximum_width, maximum)
    assert totals == saved["totals"]
    assert maximum_steps == saved["maximum_completed_loops_before_outcome"]
    assert maximum_width == saved["maximum_normalized_width_visited"]
    for cycle in cycles:
        assert len(cycle) == 2
        for middle, width in cycle:
            first = integer_pair(middle, width, 7)
            second = integer_pair(first["middle"], first["middle_width"], 7)
            assert first["kind"] == second["kind"] == "loop"
            assert (second["middle"], second["middle_width"]) == pad(middle, width, 1)
    return len(expected_inputs), actual_pair_evaluations


def check_family(certificate):
    expected_parameters = [(parameter, phase)
                           for parameter in list(range(17)) + [32, 64, 128]
                           for phase in (0, 1)]
    assert [(row["parameter"], row["phase"]) for row in certificate["family_samples"]] == expected_parameters
    for row in certificate["family_samples"]:
        t, phase = row["parameter"], row["phase"]
        digits = "1" * (t + phase) + "101" + "0" * t
        middle, width = int(digits, 2), len(digits)
        assert (str(middle), width) == (row["middle"], row["width"])
        for exterior in (3, 7, 20):
            result = integer_pair(middle, width, exterior)
            assert result["kind"] == "loop"
            assert str(result["first_middle"]) == row["first_middle"]
            assert str(result["second_sum"]) == row["second_sum"]
            assert (str(result["middle"]), result["middle_width"]) == (row["next_middle"], row["next_width"])
            next_t, next_phase = t + phase, 1 - phase
            next_digits = "1" * (next_t + next_phase) + "101" + "0" * next_t
            assert word(result["middle"], result["middle_width"]) == next_digits
            number_word = "10" + "1" * (exterior - 2) + digits + "0" * exterior
            number = int(number_word, 2)
            first = integer_step(number)
            assert number != reversal(number, number.bit_length())
            assert bin(first)[2:].startswith("11") and bin(first)[2:].endswith("01")
            if phase == 0:
                k = exterior + t - 3
                assert number_word == "101" + "1" * k + "101" + "0" * k + "000"
    expected_symbolic = {
        "A": {"modulus_coefficient": 8, "middle_linear": -3,
              "reverse_middle_linear": 6, "reverse_middle_constant": -1,
              "first_middle_linear": 3, "first_middle_constant": -1,
              "reverse_first_linear": -6, "second_sum_linear": -3},
        "B": {"modulus_coefficient": 16, "middle_linear": -3,
              "reverse_middle_linear": 12, "reverse_middle_constant": -1,
              "first_middle_linear": 9, "first_middle_constant": -1,
              "reverse_first_linear": -15, "second_sum_linear": -6}}
    assert certificate["symbolic_family"] == expected_symbolic
    # These coefficient identities come from the geometric values of
    # 1**t, 1**(t+1), and the fixed words 101, 01, 0001.
    assert 8 * (-1) + 5 == -3 and 5 + 1 == 6
    assert 4 * (-1) + 1 == -3 and 2 * (-3) == -6
    assert 8 * (-1) + 5 == -3 and 5 * 2 + 2 == 12
    assert 16 * (-1) + 1 == -15
    for coefficients in expected_symbolic.values():
        assert coefficients["first_middle_linear"] == coefficients["middle_linear"] + coefficients["reverse_middle_linear"]
        assert coefficients["second_sum_linear"] == coefficients["first_middle_linear"] + coefficients["reverse_first_linear"]
        # At q >= 1, C + linear*q stays positive and below C.
        assert 0 < coefficients["modulus_coefficient"] + coefficients["second_sum_linear"]
        assert coefficients["second_sum_linear"] < 0


def check_certificate(certificate, check_hashes=True):
    assert certificate["schema"] == "binary-waiting-loops-v1"
    assert certificate["new_binary_existence_claim"] is False
    assert certificate["known_shell_relation"] == "K_w(A_t) = 101 1^(w+t-3) 101 0^(w+t-3) 000"
    if check_hashes:
        for name, digest in certificate["source_hashes"].items():
            assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, name
    check_family(certificate)
    for row in certificate["reset_recovery_examples"]:
        for exterior in (3, 7, 20):
            assert direct_reset_recovery(row["middle"], row["width"], row["padding"], exterior) == row["result"]
    padded, resets, cores = check_padding_and_conjugacy()
    initial_inputs, evaluated = check_classification(certificate["classification"])
    return {"status": "passed", "family_samples": len(certificate["family_samples"]),
            "family_exterior_widths": [3, 7, 20], "padded_integer_pair_cases": padded,
            "reset_recovery_integer_cases": resets, "leading_one_core_cases": cores,
            "classified_initial_middles": initial_inputs,
            "classification_integer_pair_evaluations": evaluated,
            "normalized_cycles": len(certificate["classification"]["cycles"]),
            "classification_totals": certificate["classification"]["totals"],
            "source_bindings_checked": len(certificate.get("source_hashes", {}))}


def main():
    path = ROOT / "results/binary_waiting_loops_certificate.json"
    report = check_certificate(json.loads(path.read_text()))
    report["certificate_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    (ROOT / "results/binary_waiting_loops_validation.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
