"""Exact digit dynamics and a logarithmic short absorption-phase reduction."""

from array import array
import time


def digit_core_step(digits, base):
    """Evaluate normalized F with fixed-width least-first digit columns."""
    width = len(digits)
    if width == 0:
        return ([1], 0) if base == 2 else "image_outside_width"
    intermediate, carry = [], base-1
    for index, digit in enumerate(digits):
        total = digit+(digits[width-index] if index else 0)+carry
        carry, output = divmod(total, base)
        intermediate.append(output)
    top = digits[0]-1+carry
    if not 0 <= top < base:
        return "central_outside_width"
    intermediate.append(top)
    output, carry = [], 1
    for index in range(width+1):
        carry, digit = divmod(intermediate[index]+intermediate[width-index]+carry, base)
        output.append(digit)
    if carry:
        return "image_outside_width"
    removed = 0
    while (len(output)-2*removed >= 2 and output[removed] == 0
           and output[-1-removed] == base-1):
        removed += 1
    return output[removed:len(output)-removed], removed


def reduced_seed(base, last_digit):
    """Return Q_b(d) in least-first order, preserving its three-digit width."""
    return [last_digit, 2*last_digit % base, last_digit-1+2*last_digit//base]


def trace_digit_core(base, initial, *, max_steps=512, max_width=8192, max_seconds=5):
    """Exact repetition or termination; every resource cap stays unresolved."""
    if not 2 <= base < 2**32 or not initial or any(not 0 <= d < base for d in initial):
        raise ValueError("a nonempty fixed-width word and base in [2,2**32) are required")
    if min(max_steps, max_width, max_seconds) <= 0:
        raise ValueError("positive resource limits are required")
    digits = list(initial)
    seen, history, absorption_events = {}, [], []
    started = time.monotonic()
    maximum_width, total_removed = len(digits), 0
    for step in range(max_steps+1):
        # Native byte order is only an in-memory equality key, never an artifact format.
        key = array("I", digits).tobytes()
        if key in seen:
            cycle_start, earlier_removed = seen[key]
            cycle = []
            for state in history[cycle_start:]:
                word = array("I")
                word.frombytes(state)
                cycle.append(list(reversed(word)))
            period, gain = step-cycle_start, total_removed-earlier_removed
            assert period == 2*gain and gain > 0
            return {"status": "normalized_cycle_found", "steps_completed": step,
                    "maximum_visited_width": maximum_width, "cycle_start": cycle_start,
                    "primitive_core_period": period, "ordinary_period": 2*period,
                    "shell_gain": gain, "cycle_digits_most_first": cycle,
                    "absorption_events": absorption_events,
                    "elapsed_seconds": time.monotonic()-started}
        reason = ("width_limit" if len(digits) > max_width else "step_limit" if step == max_steps
                  else "time_limit" if time.monotonic()-started > max_seconds else None)
        if reason:
            return {"status": "unresolved_"+reason, "steps_completed": step,
                    "maximum_visited_width": maximum_width,
                    "terminal_digits_most_first": list(reversed(digits)),
                    "absorption_events": absorption_events,
                    "elapsed_seconds": time.monotonic()-started}
        seen[key] = step, total_removed
        history.append(key)
        result = digit_core_step(digits, base)
        if isinstance(result, str):
            return {"status": result, "steps_completed": step,
                    "maximum_visited_width": maximum_width,
                    "terminal_digits_most_first": list(reversed(digits)),
                    "absorption_events": absorption_events,
                    "elapsed_seconds": time.monotonic()-started}
        digits, removed = result
        if removed:
            absorption_events.append({"step": step, "removed_pairs": removed,
                                      "output_width": len(digits)})
        total_removed += removed
        maximum_width = max(maximum_width, len(digits))
    raise AssertionError("bounded trace must return")
