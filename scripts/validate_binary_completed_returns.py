#!/usr/bin/env python3
"""Independent full-integer validation; imports no lychrelf arithmetic."""
import hashlib
import json
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]

STATES = ((6, 96), (9, 72), (18, 72), (27, 108), (54, 108),
          (81, 81), (22, 75), (127, 127), (126, 127), (125, 95),
          (122, 95), (119, 71), (104, 95), (101, 107), (80, 95),
          (77, 101), (32, 95), (29, 98), (64, 95), (61, 97), (0, 95))


def rev(number):
    return int(bin(number)[:1:-1], 2)


def step(number):
    return number + rev(number)


def assemble(middle, width, high=96, low=6):
    return (high << (width + 7)) + (middle << 7) + low


def extract(number):
    width = number.bit_length() - 14
    return number % 128, number >> (width + 7), (number >> 7) % (1 << width), width


def carry(number, after):
    low, high, _, width = extract(number)
    low_reversed = int(format(low, "07b")[::-1], 2)
    return (after >> (width + 7)) - high - low_reversed


def prefix(middle, width, claimed=None):
    number = assemble(middle, width)
    palindromes, rows = [], []
    for index in range(20):
        assert extract(number)[:2] == STATES[index]
        if number == rev(number):
            palindromes.append(index)
        after = step(number)
        _, _, mid, ell = extract(number)
        row = {"index": index, "middle": str(mid), "width": ell,
               "carry": carry(number, after)}
        rows.append(row)
        if extract(after)[:2] != STATES[index + 1]:
            result = {"status": "prefix_exit", "failure_index": index,
                      "palindrome_phases": palindromes}
            break
        number = after
    else:
        _, _, mid, ell = extract(number)
        result = {"status": "prefix_complete", "middle": mid, "width": ell,
                  "core": mid - (1 << (ell - 1)), "core_width": ell - 1,
                  "palindrome_phases": palindromes}
    if claimed is not None:
        assert all(claimed[key] == value for key, value in result.items())
        assert len(claimed["trace"]) == len(rows)
        for expected, actual in zip(claimed["trace"], rows):
            assert all(expected[key] == value for key, value in actual.items())
    result["carries"] = [row["carry"] for row in rows]
    return result, number


def strip(number):
    _, _, mid, width = extract(number)
    digits = format(mid, "0{}b".format(width)) if width else ""
    while len(digits) >= 2 and digits[0] == "1" and digits[-1] == "0":
        digits = digits[1:-1]
    return [int(digits, 2) if digits else 0, len(digits)]


def full_core(core, width):
    base = 1 << width
    number = assemble(base + core, width + 1, 95, 0)
    first = step(number)
    x, y, mid, ell = extract(first)
    if y == 95:
        return {"status": "first_carry_failure", "z": mid - 2 * base}
    assert (x, y, ell) == (125, 96, width + 1)
    second = step(first)
    x2, y2, mid2, ell2 = extract(second)
    assert x2 == 0 and ell2 == width + 2
    if y2 == 95:
        return {"status": "loop", "z": mid, "value": mid2 - 2 * base, "width": width + 1}
    assert y2 == 96
    return {"status": "reset", "z": mid, "value": mid2, "width": width + 2}


def check_recovery(number, claimed):
    numbers = [number]
    for _ in range(4):
        numbers.append(step(numbers[-1]))
    assert [extract(value)[:2] for value in numbers] == [(0, 95), (125, 96), (0, 96), (3, 96), (6, 96)]
    expected = {"reset_middle": extract(numbers[2])[2], "reset_width": extract(numbers[2])[3],
                "first_recovery_middle": extract(numbers[3])[2],
                "final_middle": extract(numbers[4])[2], "final_width": extract(numbers[4])[3],
                "recovery_high_carries": [carry(numbers[2], numbers[3]), carry(numbers[3], numbers[4])],
                "prescribed_zero_carry_recovery": carry(numbers[3], numbers[4]) == 0,
                "recovery_palindrome": numbers[3] == rev(numbers[3])}
    assert claimed == expected
    return numbers[-1]


def check_control(entry):
    middle, width = entry["input"]
    result = entry["result"]
    p, number = prefix(middle, width, result["prefix"])
    safe = not p["palindrome_phases"]
    if p["status"] != "prefix_complete":
        assert result["status"] == "prefix_exit"
        return
    initial_width = width
    seen = {}
    for count in range(result["loops"] + 1):
        normalized = strip(number)
        if result["status"] == "proved_infinite_wait":
            if count == result["loops"]:
                assert normalized == result["normalized_path"][result["cycle_start"]]
                assert extract(number)[2:] == (int(result["terminal_middle"]), result["terminal_width"])
                break
            assert normalized == result["normalized_path"][count]
            assert tuple(normalized) not in seen
            seen[tuple(normalized)] = count
        if count == result["loops"]:
            assert result["status"] == "completed"
            assert list(map(str, extract(number)[2:])) == [result["reset_source"][0], str(result["reset_source"][1])]
            final = check_recovery(number, result["recovery"])
            assert extract(final)[2:] == (result["final_middle"], result["final_width"])
            assert result["final_width"] == initial_width + 16 + count
            assert result["raw_steps"] == 24 + 2 * count
            safe = safe and not result["recovery"]["recovery_palindrome"]
            break
        first, second = step(number), step(step(number))
        assert extract(first)[:2] == (125, 96)
        assert extract(second)[:2] == (0, 95)
        assert number != rev(number) and first != rev(first)
        number = second
    assert result["nonpalindromic"] == safe


def digest(rows):
    return hashlib.sha256(json.dumps(rows, sort_keys=True).encode()).hexdigest()


def validate(certificate):
    for name, expected in certificate["source_hashes"].items():
        assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == expected, name
    # Reconstruct the four operation classes from full exterior column sums.
    allowed = []
    for index, ((low, high), target) in enumerate(zip(STATES, STATES[1:])):
        bottom = low + int(format(high, "07b")[::-1], 2)
        alpha = bottom // 128
        h0 = high + int(format(low, "07b")[::-1], 2)
        matches = []
        for h in (0, 1):
            overflow = int(h0 + h >= 128)
            top = (h0 + h) // (2 if overflow else 1)
            if (bottom % 128, top) == target:
                matches.append(h)
        op = "F" if matches == [0, 1] else ("L" if matches == [1] else ("P" if index == 19 else "Z"))
        assert certificate["prefix_operations"][index] == [op, alpha]
        allowed.append(matches)
    assert [i for i, (x, y) in enumerate(STATES) if x == int(format(y, "07b")[::-1], 2)] == certificate["palindrome_phases"]
    finite = [prefix(middle, width)[0] for width in range(9) for middle in range(1 << width)]
    assert digest(finite) == certificate["small_prefix_digest"]
    cores = [full_core(x, ell) for ell in range(10) for x in range(1 << ell)]
    assert digest(cores) == certificate["core_controls_digest"]
    for entry in certificate["controls"]:
        check_control(entry)
    for entry in certificate["reset_reinjections"]:
        middle, width = entry["input"]
        padding = entry["padding"]
        digits = "1" * padding + format(middle, "0{}b".format(width)) + "0" * padding
        middle, width = int(digits, 2), len(digits)
        final = check_recovery(assemble(middle, width, 95, 0), entry["result"]["recovery"])
        _, _, mid, ell = extract(final)
        p, _ = prefix(mid, ell, entry["result"]["next_prefix"])
        assert entry["result"]["nonpalindromic"] == (not p["palindrome_phases"] and not entry["result"]["recovery"]["recovery_palindrome"])
    assert certificate["infinite_completed_returns_proved"] is False
    return {"status": "passed", "source_bindings": len(certificate["source_hashes"]),
            "small_prefix_inputs": len(finite), "core_controls": len(cores), "full_return_controls": len(certificate["controls"]),
            "reset_reinjection_controls": len(certificate["reset_reinjections"]),
            "free_prefix_carry_indices": [i for i, choices in enumerate(allowed) if len(choices) == 2]}


def main():
    path = ROOT / "results/binary_completed_returns_certificate.json"
    result = validate(json.loads(path.read_text()))
    result["certificate_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    (ROOT / "results/binary_completed_returns_validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))

if __name__ == "__main__":
    main()
