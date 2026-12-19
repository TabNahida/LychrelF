"""Discover empirical affine run-length cycles, without claiming a proof.

Each phase has a fixed sequence of run digits and run lengths u + v*m.
The first three cycles fit a proposal; subsequent cycles check it. A finite
match never certifies that reverse-and-add preserves the family for all m.
"""

from itertools import groupby

from .core import is_palindrome


def run_length(digits):
    """Encode canonical least-first digits as most-first (digit, count) runs."""
    return tuple((digit, sum(1 for _ in run))
                 for digit, run in groupby(reversed(digits)))


def find_affine_cycle(states, max_period=12, min_cycles=6, max_start=64):
    """Return the first matching growing run family, or None.

    Every supplied state from the chosen start through the end is checked,
    including partial final cycles. Input states should be a single exact
    trajectory; this function checks shape, not the transition operation.
    """
    if max_period < 1 or min_cycles < 4 or max_start < 0:
        raise ValueError("need max_period >= 1, min_cycles >= 4, max_start >= 0")
    if any(is_palindrome(state) for state in states):
        return None
    encoded = [run_length(state) for state in states]
    signatures = [tuple(digit for digit, _ in runs) for runs in encoded]
    lengths = [tuple(count for _, count in runs) for runs in encoded]
    for period in range(1, max_period + 1):
        last_start = min(max_start, len(states) - min_cycles * period)
        for start in range(last_start + 1):
            phases = []
            for phase in range(period):
                index = start + phase
                sig, initial = signatures[index], lengths[index]
                if signatures[index + period] != sig:
                    break
                delta = tuple(b - a for a, b in
                              zip(initial, lengths[index + period]))
                if any(d < 0 for d in delta):
                    break  # negative lengths cannot define an infinite family
                matches = all(
                    signatures[j] == sig and
                    lengths[j] == tuple(a + ((j - index) // period) * d
                                        for a, d in zip(initial, delta))
                    for j in range(index + 2 * period, len(states), period)
                )
                if not matches:
                    break
                phases.append({"phase": phase, "digits_most_first": list(sig),
                               "initial_lengths": list(initial),
                               "growth_per_cycle": list(delta)})
            if len(phases) != period:
                continue
            if not any(any(p["growth_per_cycle"]) for p in phases):
                continue
            full_cycles = (len(states) - start) // period
            return {
                "status": "empirical_pattern",
                "start_step": start,
                "period": period,
                "fit_cycles": 3,
                "checked_full_cycles": full_cycles,
                "validation_cycles": full_cycles - 3,
                "checked_through_step": len(states) - 1,
                "parameter": "m >= 0; phase j occurs at start_step + period*m + j",
                "phases": phases,
                "proof_obligations": [
                    "Prove every phase transition for every integer m >= 0.",
                    "Prove every phase is non-palindromic for every m >= 0.",
                    "Verify the finite prefix enters the family without a palindrome.",
                ],
            }
    return None
