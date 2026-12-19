"""Actual reinjection invariants and an exact finite-center recognizer.

The capped radial graph and padding observations do not prove that the
remaining free carry is eliminated on all actual reinjections.
"""
from collections import Counter, deque
from functools import lru_cache
import hashlib
import json

from .binary_completed_returns import PREFIX
from .binary_waiting_loops import normalize_middle

GROWTH = tuple(int(op in ("F", "P", "R")) for op, _ in PREFIX)


def reverse(value, width):
    return int(format(value, "0{}b".format(width))[::-1], 2) if width else 0


def prefix(middle, width, start=0):
    carries, safe = [], True
    for phase in range(start, 20):
        operation, alpha = PREFIX[phase]
        reflected = reverse(middle, width)
        safe &= phase not in (1, 3, 7, 9) or reflected != middle
        modulus = 1 << width
        total = middle + reflected + alpha
        high = total // modulus
        carries.append(high)
        if (operation in ("Z", "P") and high) or (operation == "L" and not high):
            return {"status": "prefix_exit", "failure_phase": phase, "nonpalindromic": safe}
        middle = total + (modulus if operation == "P" else -modulus if operation == "L" else 0)
        width += operation in ("F", "P")
    return {"status": "prefix_complete", "middle": middle, "width": width,
            "carries": carries, "nonpalindromic": safe}


def finish(middle, width, maximum_wait=256):
    seen = set()
    for gap in range(maximum_wait + 1):
        normalized = normalize_middle(middle, width)[:2]
        if normalized in seen:
            return {"status": "proved_infinite_wait", "gap": gap}
        seen.add(normalized)
        modulus = 1 << width
        first = middle + reverse(middle, width) - modulus
        if first < 0:
            return {"status": "first_carry_failure", "gap": gap}
        second = first + reverse(first, width) + 1
        if second >= modulus:
            reset, n = second - modulus, width + 1
            q = reset + reverse(reset, n)
            t = q + reverse(q, n)
            return {"status": "completed", "middle": t, "width": n + 1, "gap": gap,
                    "reset_middle": reset, "reset_width": n,
                    "nonpalindromic": q != reverse(q, n)}
        if gap == maximum_wait:
            return {"status": "wait_cap_incomplete", "gap": gap}
        middle, width = modulus + second, width + 1
    raise AssertionError("unreachable")


def actual_return(middle, width, start=0):
    p = prefix(middle, width, start)
    if p["status"] != "prefix_complete":
        return p
    result = finish(p["middle"], p["width"])
    result["carry_17"] = p["carries"][17 - start]
    if result["status"] == "completed":
        result["nonpalindromic"] &= p["nonpalindromic"]
    return result


def zero_padding(middle, width):
    if not middle:
        return width // 2
    return min(width - middle.bit_length(), (middle & -middle).bit_length() - 1, width // 2)


def mask(bits):
    return sum(bit << phase for phase, bit in enumerate(bits))


def initial_state(carry_17=0):
    high = [0] * 7 + [1] * 10 + [carry_17, 1, 0]
    inserted = [high[i] if op == "F" else int(op == "P") for i, (op, _) in enumerate(PREFIX)]
    return mask(alpha for _, alpha in PREFIX), mask(high), mask(inserted)


@lru_cache(None)
def radial_edges(state, pair=None):
    """Every open temporal row, without a periodic endpoint constraint."""
    low_carries, high_carries, memory = state
    result = set()
    initial_pairs = ((0, 0), (0, 1), (1, 0), (1, 1)) if pair is None else (pair,)
    for first_low, first_high in initial_pairs:
        pending = [(0, first_low, first_high, 0, 0, 0)]
        while pending:
            phase, low, high, next_low, next_high, next_memory = pending.pop()
            if phase == 20:
                result.add((next_low, next_high, next_memory))
                continue
            raw = low + high
            carry, output_low = divmod(raw + (low_carries >> phase & 1), 2)
            for inward in (0, 1):
                output_high = raw + inward - 2 * (high_carries >> phase & 1)
                if output_high not in (0, 1):
                    continue
                pending.append((phase + 1, output_low,
                    (memory >> phase & 1) if GROWTH[phase] else output_high,
                    next_low | carry << phase, next_high | inward << phase,
                    next_memory | ((output_high if GROWTH[phase] else 0) << phase)))
    return tuple(sorted(result))


def center_accepts(state, central_width, central_value):
    """Complete the exact growing center after the radial rows meet."""
    c, d, k = state
    for phase in range(20):
        total = central_value + reverse(central_value, central_width) + (c >> phase & 1)
        if total >> central_width != (d >> phase & 1):
            return False
        central_value = total % (1 << central_width)
        if GROWTH[phase]:
            central_value += (k >> phase & 1) << central_width
            central_width += 1
    return True


def recognizes(middle, width, carry_17):
    current = {initial_state(carry_17)}
    for depth in range(width // 2):
        pair = (middle >> depth & 1, middle >> (width - 1 - depth) & 1)
        current = {target for state in current for target in radial_edges(state, pair)}
        if not current:
            return False
    center_width = width % 2
    center_value = (middle >> (width // 2) & 1) if center_width else 0
    return any(center_accepts(state, center_width, center_value) for state in current)


def capped_radial_probe(state_cap=100000):
    """Keep complete outgoing rows; the first oversize frontier is incomplete."""
    front, padding_counts = {initial_state(0)}, []
    for _ in range(3):
        front = {target for state in front for target in radial_edges(state, (0, 0))}
        padding_counts.append(len(front))
    seen, queue = set(front), deque(sorted(front))
    graph_hash = hashlib.sha256()
    expanded = edge_count = accepting = 0
    status = "complete"
    while queue:
        state = queue.popleft()
        targets = radial_edges(state)
        encoded = json.dumps([state, targets], separators=(",", ":")) + "\n"
        graph_hash.update(encoded.encode())
        expanded += 1
        edge_count += len(targets)
        accepting += sum(center_accepts(state, n, x) for n, x in ((0, 0), (1, 0), (1, 1)))
        for target in targets:
            if target not in seen:
                seen.add(target)
                queue.append(target)
        if len(seen) > state_cap:
            status = "state_cap_incomplete"
            break
    return {"state_cap": state_cap, "padding_pairs": 3, "carry_17": 0,
            "padding_frontier_counts": padding_counts, "status": status,
            "expanded_states": expanded, "discovered_states": len(seen),
            "pending_states": len(queue), "complete_outgoing_edges": edge_count,
            "center_tests": 3 * expanded, "accepted_center_tests": accepting,
            "ordered_complete_rows_sha256": graph_hash.hexdigest(),
            "all_width_carry_exclusion_asserted": False}


def modular_table():
    rows = []
    for parity in (0, 1):
        for residue in range(3):
            value, p, trace = residue, parity, []
            for operation, alpha in PREFIX[-4:]:
                value = ((2 if p else 0) * value + alpha
                         + (1 if operation == "P" else -1 if operation == "L" else 0) * (-1)**p) % 3
                p ^= operation in ("F", "P")
                trace.append([value, p])
            assert value == (2 if p else 1)
            rows.append({"initial_parity": parity, "initial_residue": residue, "trace": trace})
    return rows


def bounded_observations():
    initial = Counter()
    distinct_outputs = set()
    minimum_padding = None
    for width in range(17):
        for middle in range(1 << width):
            result = actual_return(middle, width)
            initial[result["status"]] += 1
            if result["status"] == "completed":
                output = result["middle"], result["width"]
                distinct_outputs.add(output)
                p = zero_padding(*output)
                minimum_padding = p if minimum_padding is None else min(minimum_padding, p)
                assert result["middle"] % 3 == result["reset_middle"] % 3 == 0
    following = Counter()
    for middle, width in sorted(distinct_outputs):
        result = actual_return(middle, width)
        following[result["status"]] += 1
        if result["status"] == "completed":
            following["completed_carry_17_" + str(result["carry_17"])] += 1
    padded = []
    for width in range(6, 25):
        counts = Counter()
        for middle in range(0, 1 << (width - 3), 8):
            result = prefix(middle, width)
            key = result["status"] if result["status"] != "prefix_complete" else "carry_17_" + str(result["carries"][17])
            counts[key] += 1
        padded.append({"width": width, "inputs": 1 << (width - 6), "counts": dict(sorted(counts.items()))})
    last_four, padding_histogram = Counter(), Counter()
    maximum_gap = 0
    for width in range(2, 16):
        for middle in range(1 << width):
            result = actual_return(middle, width, 16)
            last_four[result["status"]] += 1
            if result["status"] == "completed":
                padding_histogram[zero_padding(result["middle"], result["width"])] += 1
                maximum_gap = max(maximum_gap, result["gap"])
    return {"initial_middles": {"maximum_width": 16, "inputs": 131071,
                "counts": dict(sorted(initial.items())), "minimum_completed_output_padding": minimum_padding,
                "distinct_completed_outputs": len(distinct_outputs),
                "following_counts": dict(sorted(following.items()))},
            "zero_padded_prefixes": {"padding_pairs": 3, "maximum_width": 24, "inputs": 524287, "rows": padded},
            "last_four_prefix": {"minimum_width": 2, "maximum_width": 15, "inputs": 65532,
                "counts": dict(sorted(last_four.items())), "maximum_completed_gap": maximum_gap,
                "output_padding_histogram": {str(k): v for k, v in sorted(padding_histogram.items())}},
            "maximum_wait_per_attempt": 256, "palindrome_filter_used": False,
            "all_width_padding_asserted": False, "all_width_carry_elimination_asserted": False}


def build_certificate():
    controls = []
    for middle, width, bit in ((44, 11, 0), (1260, 14, 1), (16, 10, 1), (0, 6, 0), (0, 6, 1)):
        controls.append({"middle": middle, "width": width, "carry_17": bit,
                         "accepted": recognizes(middle, width, bit)})
    return {"schema": "binary-reinjection-structure-v1", "modular_last_four_table": modular_table(),
            "center_recognizer_controls": controls, "bounded_observations": bounded_observations(),
            "last_three_counterexample": {"middle": 199, "width": 8,
                "result": {key: value for key, value in actual_return(199, 8, 17).items()
                           if key != "nonpalindromic"}},
            "capped_radial_probe": capped_radial_probe(),
            "actual_infinite_completed_returns_asserted": False}
