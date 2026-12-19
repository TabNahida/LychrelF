"""Exact visible binary returns and the core escape/reinjection interface.

All infinite-wait conclusions use the previously proved padding identity.
No completed-return padding equivariance or infinite-return claim is made.
"""

import hashlib
import json

from .binary_zero_buffer import reverse_width
from .binary_variable_returns import actual_gap_pair
from .binary_waiting_loops import normalize_middle, reset_recovery

# Raw indices 0 through 19 of the visible width-seven S-to-K prefix.
# F adds at the next width, L subtracts one modulus at unchanged width,
# Z keeps a submodular sum at unchanged width, and P prepends one.
PREFIX = (
    ("F", 0), ("F", 0), ("Z", 0), ("F", 0), ("F", 0),
    ("F", 1), ("Z", 0), ("F", 1), ("F", 1), ("F", 1),
    ("F", 1), ("F", 1), ("L", 1), ("F", 1), ("L", 1),
    ("F", 1), ("L", 1), ("F", 0), ("L", 1), ("P", 1),
)
PALINDROME_PHASES = (1, 3, 7, 9)
FIXED_CARRIES = (0, 0, 0, 0, 0, 0, 0, 1, 1, 1,
                 1, 1, 1, 1, 1, 1, 1, 1, 1, 0)


def check_middle(middle, width):
    if type(middle) is not int or type(width) is not int or width < 0:
        raise ValueError("integer middle and nonnegative integer width required")
    if not 0 <= middle < 1 << width:
        raise ValueError("middle does not fit its specified width")


def prefix_transfer(middle, width):
    """Follow visible S_7-to-K_7, allowing every compatible actual carry."""
    check_middle(middle, width)
    trace, palindromes = [], []
    for index, (operation, alpha) in enumerate(PREFIX):
        if index in PALINDROME_PHASES and middle == reverse_width(middle, width):
            palindromes.append(index)
        modulus = 1 << width
        total = middle + reverse_width(middle, width) + alpha
        carry = total // modulus
        row = {"index": index, "middle": str(middle), "width": width,
               "operation": operation, "alpha": alpha, "carry": carry}
        trace.append(row)
        if (operation in ("Z", "P") and carry != 0) or (operation == "L" and carry != 1):
            return {"status": "prefix_exit", "failure_index": index,
                    "trace": trace, "palindrome_phases": palindromes}
        if operation == "F":
            middle, width = total, width + 1
        elif operation == "L":
            middle = total - modulus
        elif operation == "Z":
            middle = total
        else:
            middle, width = modulus + total, width + 1
    return {"status": "prefix_complete", "middle": middle, "width": width,
            "core": middle - (1 << (width - 1)), "core_width": width - 1,
            "trace": trace, "palindrome_phases": palindromes}


def core_escape(core, width):
    """Extend the raw binary core formula to its two exact exit branches."""
    check_middle(core, width)
    base = 1 << width
    z = core + 2 * reverse_width(core, width) + 1 - base
    if z < 0:
        return {"status": "first_carry_failure", "z": z}
    value = z + reverse_width(z, width + 1) + 1
    if value < 2 * base:
        return {"status": "loop", "z": z, "value": value, "width": width + 1}
    return {"status": "reset", "z": z, "value": value - 2 * base,
            "width": width + 2}


def reset_to_next_core(middle, width, padding=0):
    """Recover an actual reset, then attempt the next visible prefix."""
    recovery = reset_recovery(middle, width, padding)
    prefix = prefix_transfer(recovery["final_middle"], recovery["final_width"])
    return {"recovery": recovery, "next_prefix": prefix,
            "nonpalindromic": not recovery["recovery_palindrome"]
            and not prefix["palindrome_phases"]}


def completed_return(middle, width, maximum_loops=256):
    """One visible S_7 return, with explicit finite and proved-wait outcomes.

    Arithmetic continues after a palindrome so that geometric compatibility
    and nonpalindromicity remain separate recorded conditions.
    """
    if type(maximum_loops) is not int or maximum_loops < 0:
        raise ValueError("maximum_loops must be a nonnegative integer")
    prefix = prefix_transfer(middle, width)
    result = {"initial_middle": middle, "initial_width": width, "prefix": prefix,
              "nonpalindromic": not prefix["palindrome_phases"]}
    if prefix["status"] != "prefix_complete":
        return {**result, "status": "prefix_exit"}
    middle, width = prefix["middle"], prefix["width"]
    seen, path = {}, []
    for loops in range(maximum_loops + 1):
        normalized = normalize_middle(middle, width)[:2]
        if normalized in seen:
            return {**result, "status": "proved_infinite_wait", "loops": loops,
                    "cycle_start": seen[normalized], "normalized_path": path,
                    "terminal_middle": str(middle), "terminal_width": width}
        seen[normalized] = loops
        path.append(normalized)
        pair = actual_gap_pair(middle, width)
        if pair["kind"] == "reset":
            recovery = reset_recovery(middle, width)
            return {**result, "status": "completed", "loops": loops,
                    "reset_source": [str(middle), width], "recovery": recovery,
                    "final_middle": recovery["final_middle"],
                    "final_width": recovery["final_width"],
                    "raw_steps": 24 + 2 * loops,
                    "nonpalindromic": result["nonpalindromic"] and not recovery["recovery_palindrome"]}
        if pair["kind"] == "first_carry_failure":
            return {**result, "status": "first_carry_failure", "loops": loops}
        if loops == maximum_loops:
            return {**result, "status": "cap_incomplete", "loops": loops}
        middle, width = pair["middle"], pair["middle_width"]
    raise AssertionError("unreachable")


def build_certificate():
    controls = [{"input": [middle, width], "result": completed_return(middle, width)}
                for middle, width in ((0, 1), (87, 9), (44, 11), (1260, 14),
                                      (2268, 14), (3423744, 30), (311, 11))]
    reinjections = [{"input": [middle, width], "padding": padding,
                    "result": reset_to_next_core(middle, width, padding)}
                   for middle, width, padding in ((15, 4, 0), (15, 4, 2),
                                                  (15, 4, 6), (255, 8, 0), (255, 8, 2), (255, 8, 3),
                                                  (63, 6, 0), (63, 6, 1))]
    small = []
    for width in range(9):
        for middle in range(1 << width):
            row = prefix_transfer(middle, width)
            row["carries"] = [item["carry"] for item in row.pop("trace")]
            small.append(row)
    return {"schema": "binary-completed-returns-v1",
            "small_prefix_digest": hashlib.sha256(json.dumps(small, sort_keys=True).encode()).hexdigest(),
            "core_controls_digest": hashlib.sha256(json.dumps(
                [core_escape(x, ell) for ell in range(10) for x in range(1 << ell)],
                sort_keys=True).encode()).hexdigest(), "exterior_width": 7,
            "prefix_operations": PREFIX, "palindrome_phases": PALINDROME_PHASES,
            "fixed_carries": FIXED_CARRIES, "controls": controls,
            "reset_reinjections": reinjections,
            "width_identity": "core_width_after_reinjection = core_width_before_reset + 16",
            "infinite_completed_returns_proved": False}
