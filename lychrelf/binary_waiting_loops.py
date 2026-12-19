"""Actual finite-middle waiting loops, padding, and reset recovery.

The explicit infinite family is a reparametrization of a known binary
shell. No new binary existence theorem or full infinite-orbit classification
is asserted.
"""

from .binary_variable_returns import actual_gap_pair
from .binary_zero_buffer import reverse_width


def pad_middle(middle, width, pairs=1):
    """Apply E(W)=1 W 0 repeatedly, preserving the specified width."""
    if any(type(value) is not int for value in (middle, width, pairs)):
        raise ValueError("integer middle, width, and padding count are required")
    if width < 0 or pairs < 0 or not 0 <= middle < 1 << width:
        raise ValueError("invalid middle or width")
    return (((1 << pairs) - 1) << (width + pairs)) + (middle << pairs), width + 2 * pairs


def normalize_middle(middle, width):
    pad_middle(middle, width, 0)
    removed = 0
    while width >= 2 and middle >= 1 << (width - 1) and middle % 2 == 0:
        middle = (middle - (1 << (width - 1))) // 2
        width -= 2
        removed += 1
    return middle, width, removed


def waiting_family(parameter, phase=0):
    if type(parameter) is not int or parameter < 0 or phase not in (0, 1):
        raise ValueError("a nonnegative parameter and a binary phase are required")
    width = 2 * parameter + 3 + phase
    return (1 << width) - 3 * (1 << parameter), width


def reset_recovery(middle, width, padding=0):
    """Evaluate the actual reset and distinguish prescribed carry recovery."""
    pair = actual_gap_pair(middle, width)
    if pair["kind"] != "reset":
        raise ValueError("the unpadded middle must take the reset branch")
    if type(padding) is not int or padding < 0:
        raise ValueError("padding must be a nonnegative integer")
    reset_middle, reset_width = pair["middle"], pair["middle_width"]
    first = reset_middle + reverse_width(reset_middle, reset_width)
    assert first < 1 << reset_width
    final = first + reverse_width(first, reset_width)
    actual_reset = reset_middle << padding
    actual_width = reset_width + 2 * padding
    carry = (final << padding) >> actual_width
    return {"reset_middle": actual_reset, "reset_width": actual_width,
            "first_recovery_middle": first << padding,
            "final_middle": final << padding, "final_width": actual_width + 1,
            "recovery_high_carries": [0, carry],
            "prescribed_zero_carry_recovery": carry == 0,
            "recovery_palindrome": first == reverse_width(first, reset_width)}


def classify_initial_middles(maximum_width=12, maximum_maps=64, maximum_visited_width=64):
    """Classify a finite initial range by proved cycles or actual exits."""
    if any(type(value) is not int or value < 1
           for value in (maximum_width, maximum_maps, maximum_visited_width)):
        raise ValueError("positive integer caps are required")
    rows, cycle_set = [], set()
    totals = {kind: 0 for kind in ("first_carry_failure", "reset", "cycle", "cap_incomplete")}
    maximum_steps, maximum_width_seen = 0, 0
    for initial_width in range(maximum_width + 1):
        for initial in range(1 << initial_width):
            middle, width, initial_padding = normalize_middle(initial, initial_width)
            seen, path, removed, maximum = {}, [], [], width
            steps, cycle, status = 0, None, None
            while True:
                if (middle, width) in seen:
                    start = seen[(middle, width)]
                    entries = tuple(path[start:])
                    cycle = min(entries[index:] + entries[:index] for index in range(len(entries)))
                    cycle_set.add(cycle)
                    assert sum(removed[start:]) * 2 == len(cycle)
                    status = "cycle"
                    break
                if steps >= maximum_maps or width > maximum_visited_width:
                    status = "cap_incomplete"
                    break
                seen[(middle, width)] = len(path)
                path.append((middle, width))
                result = actual_gap_pair(middle, width)
                if result["kind"] != "loop":
                    status = result["kind"]
                    break
                middle, width, absorption = normalize_middle(result["middle"], result["middle_width"])
                removed.append(absorption)
                steps += 1
                maximum = max(maximum, width)
            totals[status] += 1
            maximum_steps = max(maximum_steps, steps)
            maximum_width_seen = max(maximum_width_seen, maximum)
            rows.append({"initial": initial, "initial_width": initial_width,
                         "initial_padding": initial_padding, "completed_loops": steps,
                         "status": status, "terminal": [middle, width],
                         "maximum_normalized_width": maximum, "cycle": cycle})
    cycles = sorted(cycle_set)
    cycle_index = {cycle: index for index, cycle in enumerate(cycles)}
    for row in rows:
        row["cycle_index"] = cycle_index[row["cycle"]] if row["cycle"] is not None else None
        del row["cycle"]
    return {"maximum_initial_width": maximum_width, "maximum_maps": maximum_maps,
            "maximum_visited_width": maximum_visited_width, "totals": totals,
            "maximum_completed_loops_before_outcome": maximum_steps,
            "maximum_normalized_width_visited": maximum_width_seen,
            "cycles": cycles, "outcomes": rows}


def build_certificate():
    family = []
    for parameter in list(range(17)) + [32, 64, 128]:
        for phase in (0, 1):
            middle, width = waiting_family(parameter, phase)
            result = actual_gap_pair(middle, width)
            expected = waiting_family(parameter + phase, 1 - phase)
            assert result["kind"] == "loop"
            assert (result["middle"], result["middle_width"]) == expected
            family.append({"parameter": parameter, "phase": phase,
                           "middle": str(middle), "width": width,
                           "first_middle": str(result["first_middle"]),
                           "second_sum": str(result["second_sum"]),
                           "next_middle": str(result["middle"]),
                           "next_width": result["middle_width"]})
    reset_examples = []
    for middle, width in ((3, 2), (15, 4), (63, 6)):
        for padding in (0, 1, 2, 7, 32):
            reset_examples.append({"middle": middle, "width": width, "padding": padding,
                                   "result": reset_recovery(middle, width, padding)})
    return {"schema": "binary-waiting-loops-v1",
            "scope": "Actual finite middles at K_w for every exterior width w >= 3",
            "family_samples": family, "reset_recovery_examples": reset_examples,
            "classification": classify_initial_middles(),
            "symbolic_family": {
                "A": {"modulus_coefficient": 8, "middle_linear": -3,
                      "reverse_middle_linear": 6, "reverse_middle_constant": -1,
                      "first_middle_linear": 3, "first_middle_constant": -1,
                      "reverse_first_linear": -6, "second_sum_linear": -3},
                "B": {"modulus_coefficient": 16, "middle_linear": -3,
                      "reverse_middle_linear": 12, "reverse_middle_constant": -1,
                      "first_middle_linear": 9, "first_middle_constant": -1,
                      "reverse_first_linear": -15, "second_sum_linear": -6}},
            "known_shell_relation": "K_w(A_t) = 101 1^(w+t-3) 101 0^(w+t-3) 000",
            "new_binary_existence_claim": False}
