"""Independently enumerate all carry choices and replay complete integers."""
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECKPOINT = "results/language_checkpoint_verification.json"
CHECKPOINT_SHA = "3187e9591786828b3adb47214accf26c649b581271426515879b8c96f607a444"
CERTIFICATE = "results/binary_waiting_absorption_certificate.json"


def digest(name):
    return sha256((ROOT / name).read_bytes()).hexdigest()


def preserve(record):
    total = 0
    for key, item in record.items():
        if key == "overview_documents_sha256":
            continue
        if key.endswith("sha256") and isinstance(item, dict):
            for path, expected in item.items():
                assert digest(path) == expected, path
                total += 1
        elif key.endswith("_sha256") and isinstance(item, str) and isinstance(record.get(key[:-7]), str):
            assert digest(record[key[:-7]]) == item, record[key[:-7]]
            total += 1
        elif isinstance(item, dict):
            total += preserve(item)
    return total


def independent_row(state):
    """Enumerate every six-bit high-carry vector before evaluating columns."""
    c, d, memory = state
    output = []
    for letter in range(4):
        choices = set()
        for inward in product((0, 1), repeat=6):
            low, high = letter % 2, letter // 2
            new_low, new_high, new_memory = 0, 0, 0
            for phase in range(6):
                total = low + high
                left = total + inward[phase] - 2 * ((d >> phase) & 1)
                if left < 0 or left > 1:
                    break
                right = total + ((c >> phase) & 1)
                new_low += (right // 2) << phase
                new_high += inward[phase] << phase
                low = right % 2
                if phase % 2:
                    high = (memory >> phase) & 1
                    new_memory += left << phase
                else:
                    high = left
            else:
                choices.add(((new_low, new_high, new_memory), (low, high)))
        output.extend([letter, list(target), list(pair)] for target, pair in sorted(choices))
    return output


def reversal(value, width):
    answer = 0
    for _ in range(width):
        answer = 2 * answer + value % 2
        value //= 2
    return answer


def independent_centers(state):
    low, high, memory = state
    mask = 0
    for index, (width, value) in enumerate(((0, 0), (1, 0), (1, 1))):
        for phase in range(6):
            total = value + reversal(value, width) + ((low >> phase) & 1)
            if total // (2 ** width) != ((high >> phase) & 1):
                break
            value = total % (2 ** width)
            if phase % 2:
                value += ((memory >> phase) & 1) * (2 ** width)
                width += 1
        else:
            mask += 1 << index
    return mask


def full_integer_wait(middle, width):
    """Extract the middle after two ordinary additions at exterior K_7."""
    number = (95 << (width + 7)) + (middle << 7)
    first = number + int(bin(number)[2:][::-1], 2)
    if first & 127 != 125 or first >> (width + 7) != 96:
        return None
    second = first + int(bin(first)[2:][::-1], 2)
    if second & 127 or second >> (width + 8) != 95:
        return None
    return (second >> 7) & ((1 << (width + 1)) - 1), width + 1


def full_integer_recovery(middle, width):
    number = (95 << (width + 7)) + (middle << 7)
    for low, high, growth in ((125, 96, 0), (0, 96, 1), (3, 96, 0), (6, 96, 1)):
        number += int(bin(number)[2:][::-1], 2)
        width += growth
        if number & 127 != low or number >> (width + 7) != high:
            return None
    return (number >> 7) & ((1 << width) - 1), width


def padding(value, width):
    result = 0
    while width >= 2 and value // (1 << (width - 1)) == 1 and value % 2 == 0:
        value = (value - (1 << (width - 1))) // 2
        width -= 2
        result += 1
    return result


def check_controls(control):
    assert control["maximum_initial_width"] == 12 and control["maximum_waits"] == 12
    records, resets, successes = [], [], [0] * 12
    for width in range(13):
        for value in range(1 << width):
            p = padding(value, width)
            middle, n, path = value, width, []
            for step in range(13):
                recovery = full_integer_recovery(middle, n) if step >= 3 else None
                if recovery is not None:
                    final, final_width = recovery
                    digits = format(final, f"0{final_width}b")
                    zeros = min(final_width // 2, len(digits) - len(digits.lstrip('0')),
                                len(digits) - len(digits.rstrip('0')))
                    assert zeros >= p + step // 3 + 2
                    resets.append([value, width, p, step, final, final_width, zeros])
                if step == 12:
                    break
                result = full_integer_wait(middle, n)
                if result is None:
                    break
                middle, n = result
                amount = padding(middle, n)
                assert amount >= p + (step + 1) // 3
                successes[step] += 1
                path.append([middle, n, amount])
            records.append([value, width, p, path])
    assert control["initial_middles"] == len(records) == 8191
    assert control["successful_prefix_counts"] == successes
    assert control["rows_digest"] == sha256(json.dumps(records, separators=(",", ":")).encode()).hexdigest()
    assert control["finite_resets_after_at_least_three_waits"] == len(resets)
    assert control["reset_rows_digest"] == sha256(json.dumps(resets, separators=(",", ":")).encode()).hexdigest()
    return {"initial_middles": len(records), "successful_wait_prefixes": sum(successes),
            "whole_integer_additions_for_successes": 2 * sum(successes),
            "finite_reset_guard_bound_controls": len(resets)}


def verify_graph(certificate):
    assert certificate["operations"] == [["L", 0], ["P", 1]] * 3
    initial = (42, 21, 42)
    assert certificate["initial"] == list(initial)
    row = independent_row(initial)
    assert certificate["first_row"] == row
    roots = sorted({tuple(target) for _, target, pair in row if pair[0] == 1})
    assert certificate["bad_roots"] == [list(s) for s in roots]
    table = {tuple(record["state"]): record for record in certificate["states"]}
    assert len(table) == len(certificate["states"])
    visited, pending, edges = set(roots), list(roots), 0
    for state in pending:
        expected = independent_row(state)
        assert state in table and table[state]["row"] == expected
        assert table[state]["center_mask"] == independent_centers(state) == 0
        edges += len(expected)
        for _, target, _ in expected:
            target = tuple(target)
            if target not in visited:
                visited.add(target)
                pending.append(target)
    assert visited == set(table) and len(visited) == 16 and len(roots) == 8
    small = []
    for width in (0, 1):
        for value in range(1 << width):
            result = value, width
            for _ in range(3):
                result = full_integer_wait(*result)
                if result is None:
                    break
            if result is not None:
                assert padding(*result) >= 1
            small.append([value, width, list(result) if result is not None else None])
    assert certificate["small_input_controls"] == small
    control = certificate["two_wait_sharpness_control"]
    assert control == {"source": [33, 6], "after_one": [83, 7], "after_two": [199, 8]}
    assert full_integer_wait(*control["source"]) == tuple(control["after_one"])
    assert full_integer_wait(*control["after_one"]) == tuple(control["after_two"])
    assert padding(*control["after_two"]) == 0
    failure = certificate["failed_image_inclusion"]
    assert failure == {"trajectory": [[65, 7], [163, 8], [383, 9], [1018, 10]],
                       "stripped_output": [253, 8], "required_preimage_width": 7,
                       "one_wait_preimages": []}
    for source, target in zip(failure["trajectory"], failure["trajectory"][1:]):
        assert full_integer_wait(*source) == tuple(target)
    assert 2 * 253 + (1 << 9) == 1018
    assert not [value for value in range(128) if full_integer_wait(value, 7) == (253, 8)]
    return {"reachable_states": len(visited), "bad_roots": len(roots),
            "input_labelled_edges": edges, "negative_finite_centers": 3 * len(visited)}


def validate(certificate):
    assert certificate["schema"] == "binary-waiting-absorption-v1"
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    count = preserve(json.loads((ROOT / CHECKPOINT).read_text()))
    assert count == 901
    for name, expected in certificate["source_hashes"].items():
        assert digest(name) == expected, name
    backward = json.loads((ROOT / "results/binary_backward_padding_validation.json").read_text())
    assert backward["status"] == "passed" and backward["universal_three_wait_recovery_padding_proved"]
    assert digest("results/binary_backward_padding_certificate.json.gz") == backward["certificate_sha256"]
    assert not certificate["full_orbit_classification_asserted"]
    return {"status": "universal_three_wait_absorption_independently_verified",
            "preserved_non_overview_bindings": count, "imports_producer_arithmetic": False,
            "carry_graph": verify_graph(certificate), "bounded_controls": check_controls(certificate["bounded_controls"]),
            "iterated_bound_basis": "The complete graph proves the three-wait lemma; induction uses the frozen E/W commutation with equivalent domains.",
            "finite_reset_guard_bound_basis": "The independent last-three-waits recovery theorem supplies three guards; preceding groups of three waits add commuting E pairs.",
            "certificate": CERTIFICATE, "certificate_sha256": digest(CERTIFICATE)}


if __name__ == "__main__":
    result = validate(json.loads((ROOT / CERTIFICATE).read_text()))
    (ROOT / "results/binary_waiting_absorption_validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))
