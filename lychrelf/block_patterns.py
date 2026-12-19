"""Bounded discovery of repeated-word cycles by aligned chunk run encoding.

A phase may choose a fixed prefix, a chunk width, and a fixed suffix.
Equal adjacent chunks are run encoded; repetition counts must be affine
in the cycle parameter. This is deliberately a restricted proposal search,
not a complete algorithm for arbitrary concatenations of repeated words.
"""

from itertools import groupby

from .core import is_palindrome


def expand_phase(phase, parameter=0):
    """Expand a block phase to the core's least-significant-first digits."""
    if not isinstance(parameter, int) or isinstance(parameter, bool) or parameter < 0:
        raise ValueError("parameter must be a nonnegative integer")
    word = tuple(d for segment in phase["segments"]
                 for _ in range(segment["initial_repeats"] +
                                parameter * segment["growth_per_cycle"])
                 for d in segment["word"])
    return word[::-1]


def find_block_cycle(states, max_period=12, min_cycles=6, max_start=64,
                     max_block_width=4):
    """Find an empirical chunk-run cycle and check every remaining state.

    Each phase independently chooses width 1..max_block_width and prefix
    length 0..width-1. The final partial chunk is its fixed suffix. A match
    still requires exact family certification and a checked seed prefix.
    """
    parameters = (max_period, min_cycles, max_start, max_block_width)
    if any(not isinstance(v, int) or isinstance(v, bool) for v in parameters):
        raise ValueError("search bounds must be integers")
    if max_period < 1 or min_cycles < 4 or max_start < 0 or max_block_width < 1:
        raise ValueError("invalid block search bounds")
    if any(is_palindrome(s) for s in states):
        return None
    words = [tuple(reversed(state)) for state in states]
    cache = {}

    def encoding(index, width, offset):
        key = (index, width, offset)
        if key not in cache:
            word = words[index]
            stop = offset + ((len(word) - offset) // width) * width
            if stop <= offset:
                cache[key] = None
            else:
                chunks = (word[j:j + width] for j in range(offset, stop, width))
                runs = [(chunk, sum(1 for _ in run)) for chunk, run in groupby(chunks)]
                cache[key] = ((word[:offset], word[stop:], tuple(chunk for chunk, _ in runs)),
                              tuple(count for _, count in runs))
        return cache[key]

    def fit_phase(index, period):
        for width in range(1, max_block_width + 1):
            if (len(words[index + period]) - len(words[index])) % width:
                continue
            for offset in range(width):
                first = encoding(index, width, offset)
                second = encoding(index + period, width, offset)
                if first is None or second is None or first[0] != second[0]:
                    continue
                signature, initial = first
                delta = tuple(b - a for a, b in zip(initial, second[1]))
                if any(v < 0 for v in delta):
                    continue
                matches = True
                for j in range(index + 2 * period, len(words), period):
                    actual = encoding(j, width, offset)
                    expected = tuple(u + ((j - index) // period) * v
                                     for u, v in zip(initial, delta))
                    if actual is None or actual[0] != signature or actual[1] != expected:
                        matches = False
                        break
                if not matches:
                    continue
                prefix, suffix, chunks = signature
                segments = []
                if prefix:
                    segments.append({"word": list(prefix), "initial_repeats": 1,
                                     "growth_per_cycle": 0})
                segments.extend({"word": list(chunk), "initial_repeats": u,
                                 "growth_per_cycle": v}
                                for chunk, u, v in zip(chunks, initial, delta))
                if suffix:
                    segments.append({"word": list(suffix), "initial_repeats": 1,
                                     "growth_per_cycle": 0})
                return {"segments": segments, "chunk_width": width,
                        "prefix_length": offset}
        return None

    for period in range(1, max_period + 1):
        for start in range(min(max_start, len(states) - min_cycles * period) + 1):
            phases = []
            for j in range(period):
                phase = fit_phase(start + j, period)
                if phase is None:
                    break
                phases.append({"phase": j, **phase})
            if len(phases) != period:
                continue
            if not any(s["growth_per_cycle"] for p in phases for s in p["segments"]):
                continue
            return {
                "status": "empirical_block_pattern", "method": "aligned_chunk_runs",
                "start_step": start, "period": period, "fit_cycles": 3,
                "validation_cycles": (len(states) - start) // period - 3,
                "checked_through_step": len(states) - 1,
                "max_block_width": max_block_width,
                "phases": phases,
                "note": "Finite evidence only; exact symbolic and seed-prefix checks are required.",
            }
    return None
