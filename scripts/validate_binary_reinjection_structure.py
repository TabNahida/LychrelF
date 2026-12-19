#!/usr/bin/env python3
"""Independent full-integer experiments and open temporal-row validation."""
from collections import Counter, deque
from functools import lru_cache
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXTERIORS = ((6, 96), (9, 72), (18, 72), (27, 108), (54, 108),
             (81, 81), (22, 75), (127, 127), (126, 127), (125, 95),
             (122, 95), (119, 71), (104, 95), (101, 107), (80, 95),
             (77, 101), (32, 95), (29, 98), (64, 95), (61, 97), (0, 95))
DELTA = (1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1)
ALPHA = (0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1)


def rev(value):
    return int(bin(value)[:1:-1], 2)


def fields(number):
    width = number.bit_length() - 14
    return (number % 128, number >> (width + 7)), (number >> 7) % (1 << width), width


def full_prefix(middle, width, start=0):
    low, high = EXTERIORS[start]
    number = (high << (width + 7)) + (middle << 7) + low
    carries = []
    for phase in range(start, 20):
        length = number.bit_length()
        following = number + rev(number)
        exterior, _, _ = fields(following)
        if exterior != EXTERIORS[phase + 1] or following.bit_length() - length != DELTA[phase]:
            return None, None
        source = EXTERIORS[phase]
        low_reversed = int(format(source[0], "07b")[::-1], 2)
        carries.append((following >> (length - 7)) - source[1] - low_reversed)
        number = following
    return number, carries


def full_attempt(middle, width, start=0):
    number, carries = full_prefix(middle, width, start)
    if number is None:
        return {"status": "prefix_exit"}
    seen = set()
    for gap in range(257):
        exterior, middle, width = fields(number)
        assert exterior == (0, 95)
        digits = format(middle, "0{}b".format(width))
        while len(digits) >= 2 and digits[0] == "1" and digits[-1] == "0":
            digits = digits[1:-1]
        if digits in seen:
            return {"status": "proved_infinite_wait"}
        seen.add(digits)
        first = number + rev(number)
        if fields(first)[0] != (125, 96):
            return {"status": "first_carry_failure"}
        second = first + rev(first)
        target, reset, reset_width = fields(second)
        if target == (0, 96):
            third = second + rev(second)
            fourth = third + rev(third)
            assert fields(third)[0] == (3, 96) and fields(fourth)[0] == (6, 96)
            _, output, output_width = fields(fourth)
            return {"status": "completed", "middle": output, "width": output_width,
                    "reset_middle": reset, "reset_width": reset_width, "gap": gap,
                    "carry_17": carries[17 - start]}
        assert target == (0, 95)
        if gap == 256:
            return {"status": "wait_cap_incomplete"}
        number = second
    raise AssertionError("unreachable")


def padding(middle, width):
    digits = format(middle, "0{}b".format(width)) if width else ""
    count = 0
    while len(digits) >= 2 and digits[0] == digits[-1] == "0":
        count += 1
        digits = digits[1:-1]
    return count


def verify_observations(claimed):
    counts, outputs = Counter(), set()
    minimum = None
    for width in range(17):
        for middle in range(1 << width):
            row = full_attempt(middle, width)
            counts[row["status"]] += 1
            if row["status"] == "completed":
                outputs.add((row["middle"], row["width"]))
                p = padding(row["middle"], row["width"])
                minimum = p if minimum is None else min(minimum, p)
                assert row["middle"] % 3 == row["reset_middle"] % 3 == 0
    following = Counter()
    for middle, width in sorted(outputs):
        row = full_attempt(middle, width)
        following[row["status"]] += 1
        if row["status"] == "completed":
            following["completed_carry_17_" + str(row["carry_17"])] += 1
    initial = {"maximum_width": 16, "inputs": 131071, "counts": dict(sorted(counts.items())),
               "minimum_completed_output_padding": minimum, "distinct_completed_outputs": len(outputs),
               "following_counts": dict(sorted(following.items()))}
    assert claimed["initial_middles"] == initial
    padded = []
    for width in range(6, 25):
        counts = Counter()
        for middle in range(0, 1 << (width - 3), 8):
            number, carries = full_prefix(middle, width)
            counts["prefix_exit" if number is None else "carry_17_" + str(carries[17])] += 1
        padded.append({"width": width, "inputs": 1 << (width - 6), "counts": dict(sorted(counts.items()))})
    assert claimed["zero_padded_prefixes"] == {
        "padding_pairs": 3, "maximum_width": 24, "inputs": 524287, "rows": padded}
    counts, histogram, maximum_gap = Counter(), Counter(), 0
    for width in range(2, 16):
        for middle in range(1 << width):
            row = full_attempt(middle, width, 16)
            counts[row["status"]] += 1
            if row["status"] == "completed":
                histogram[padding(row["middle"], row["width"])] += 1
                maximum_gap = max(maximum_gap, row["gap"])
    assert claimed["last_four_prefix"] == {
        "minimum_width": 2, "maximum_width": 15, "inputs": 65532,
        "counts": dict(sorted(counts.items())), "maximum_completed_gap": maximum_gap,
        "output_padding_histogram": {str(k): v for k, v in sorted(histogram.items())}}
    assert claimed["maximum_wait_per_attempt"] == 256
    assert claimed["palindrome_filter_used"] is False
    assert claimed["all_width_padding_asserted"] is False
    assert claimed["all_width_carry_elimination_asserted"] is False
    return {"full_integer_initial_inputs": 131071, "additional_output_attempts": len(outputs),
            "full_integer_zero_padded_prefixes": 524287, "full_integer_last_four_inputs": 65532,
            "initial_counts": initial, "last_four_completed": counts["completed"]}


def first_state(bit):
    highs = (0,) * 7 + (1,) * 10 + (bit, 1, 0)
    low = sum(value << phase for phase, value in enumerate(ALPHA))
    high = sum(value << phase for phase, value in enumerate(highs))
    inserted = sum((highs[phase] if phase != 19 else 1) << phase
                   for phase in range(20) if DELTA[phase])
    return low, high, inserted


@lru_cache(None)
def row_successors(state, pair=None):
    """Phasewise set composition, independently of the producer's DFS."""
    c, d, memory = state
    seeds = ((0, 0), (0, 1), (1, 0), (1, 1)) if pair is None else (pair,)
    current = {(a, z, 0, 0, 0) for a, z in seeds}
    for phase in range(20):
        following = set()
        for a, z, new_c, new_d, new_memory in current:
            bottom = a + z + ((c >> phase) % 2)
            for inward in range(2):
                top = a + z + inward
                if top // 2 != ((d >> phase) % 2):
                    continue
                high_digit = top % 2
                following.add((bottom % 2,
                    ((memory >> phase) % 2) if DELTA[phase] else high_digit,
                    new_c + (bottom // 2) * 2**phase, new_d + inward * 2**phase,
                    new_memory + (high_digit * 2**phase if DELTA[phase] else 0)))
        current = following
    return tuple(sorted({(c2, d2, k2) for _, _, c2, d2, k2 in current}))


def close_center(state, width, value):
    c, d, memory = state
    digits = [(value >> position) & 1 for position in range(width)]
    for phase in range(20):
        carry = (c >> phase) % 2
        result = []
        for left, right in zip(digits, reversed(digits)):
            total = left + right + carry
            result.append(total % 2)
            carry = total // 2
        if carry != ((d >> phase) % 2):
            return False
        if DELTA[phase]:
            result.append((memory >> phase) % 2)
        digits = result
    return True


def verify_probe(claimed):
    assert claimed["state_cap"] == 100000 and claimed["padding_pairs"] == 3 and claimed["carry_17"] == 0
    assert claimed["all_width_carry_exclusion_asserted"] is False
    front, counts = {first_state(0)}, []
    for _ in range(3):
        front = {target for state in front for target in row_successors(state, (0, 0))}
        counts.append(len(front))
    queue, seen = deque(sorted(front)), set(front)
    expanded = edge_count = accepting = 0
    digest = hashlib.sha256()
    while queue:
        state = queue.popleft()
        targets = row_successors(state)
        digest.update((json.dumps([state, targets], separators=(",", ":")) + "\n").encode())
        expanded += 1
        edge_count += len(targets)
        accepting += sum(close_center(state, n, x) for n, x in ((0, 0), (1, 0), (1, 1)))
        for target in targets:
            if target not in seen:
                seen.add(target)
                queue.append(target)
        if len(seen) > 100000:
            break
    actual = {"state_cap": 100000, "padding_pairs": 3, "carry_17": 0,
        "padding_frontier_counts": counts, "status": "state_cap_incomplete",
        "expanded_states": expanded, "discovered_states": len(seen), "pending_states": len(queue),
        "complete_outgoing_edges": edge_count, "center_tests": 3 * expanded,
        "accepted_center_tests": accepting, "ordered_complete_rows_sha256": digest.hexdigest(),
        "all_width_carry_exclusion_asserted": False}
    assert len(seen) > 100000 and claimed == actual
    return actual


def verify_controls(claimed):
    inputs = ((44, 11, 0), (1260, 14, 1), (16, 10, 1), (0, 6, 0), (0, 6, 1))
    result = []
    for middle, width, bit in inputs:
        states = {first_state(bit)}
        for depth in range(width // 2):
            pair = ((middle >> depth) % 2, (middle >> (width - 1 - depth)) % 2)
            states = {target for state in states for target in row_successors(state, pair)}
        accepted = any(close_center(state, width % 2, (middle >> (width // 2)) % 2 if width % 2 else 0)
                       for state in states)
        number, carries = full_prefix(middle, width)
        expected = number is not None and carries == [0]*7 + [1]*10 + [bit, 1, 0]
        assert accepted == expected
        result.append({"middle": middle, "width": width, "carry_17": bit, "accepted": accepted})
    assert claimed == result
    return len(inputs)


def validate(certificate, check_hashes=True):
    assert certificate["schema"] == "binary-reinjection-structure-v1"
    assert certificate["actual_infinite_completed_returns_asserted"] is False
    if check_hashes:
        for name, expected in certificate["source_hashes"].items():
            assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == expected, name
    residues = []
    for parity in (0, 1):
        for residue in range(3):
            expected = ([[0, 0], [0, 1], [2, 1], [1, 0]] if parity == 0 else
                        [[(2*residue + 2) % 3, 1], [(residue + 1) % 3, 0], [0, 0], [2, 1]])
            residues.append({"initial_parity": parity, "initial_residue": residue, "trace": expected})
    assert certificate["modular_last_four_table"] == residues
    controls = verify_controls(certificate["center_recognizer_controls"])
    counterexample = full_attempt(199, 8, 17)
    assert certificate["last_three_counterexample"] == {"middle": 199, "width": 8, "result": counterexample}
    assert padding(counterexample["middle"], counterexample["width"]) == 2
    observations = verify_observations(certificate["bounded_observations"])
    probe = verify_probe(certificate["capped_radial_probe"])
    return {"status": "passed", "imports_owner_arithmetic": False,
            "source_bindings_checked": len(certificate["source_hashes"]),
            "center_controls_checked": controls, "observations": observations, "capped_radial_probe": probe}


def main():
    path = ROOT / "results/binary_reinjection_structure_certificate.json"
    result = validate(json.loads(path.read_text()))
    result["certificate_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    (ROOT / "results/binary_reinjection_structure_validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
