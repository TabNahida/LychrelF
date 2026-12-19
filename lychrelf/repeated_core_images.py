"""Exact repeated normalized images via a folded F transducer.

Each predecessor language must recognize its complete E-padding closure.
The finite padding-state closure is computed completely or explicitly
reported as incomplete; incomplete closures cannot answer membership.
"""

from collections import deque
from functools import lru_cache
import time

from .core_exact_image import exact_image_center, exact_image_step, saturated_initial_mask
from .core_image_language import allowed_image_high_digits, image_carry_step


class ExactCoreImageLanguage:
    """The proved one-predecessor language, including arbitrary E padding."""

    def __init__(self, base):
        self.base = base
        self.depth = 1
        self.initial = (1, 0, saturated_initial_mask(base))
        self.complete = True

    def step(self, low, high, state):
        return exact_image_step(self.base, low, high, state)

    def center(self, digit, state):
        return exact_image_center(self.base, digit, state)

    def high_options(self, low, state):
        return tuple(high for high, _ in allowed_image_high_digits(self.base, low, state[:2]))


@lru_cache(maxsize=None)
def first_addition_sums(base, intermediate_sum, left, right):
    """Invert an interior pair of the first F addition without enumeration."""
    result = []
    for next_left in (0, 1):
        for next_right in (0, 1):
            numerator = intermediate_sum-left-next_right+base*(next_left+right)
            if numerator % 2:
                continue
            pair_sum = numerator//2
            z_low = pair_sum+left-base*next_left
            z_high = pair_sum+next_right-base*right
            if (0 <= pair_sum <= 2*base-2 and 0 <= z_low < base
                    and 0 <= z_high < base):
                result.append((pair_sum, next_left, next_right))
    return tuple(result)


class NextCoreImageLanguage:
    """Recognize the normalized image of an existing folded language.

Raw transducer states are None (before the first output pair), or
(delayed_input_low, first_left, first_right, predecessor_language_state).
The second-addition carry pair is shared by all paths and held outside
the subset. The input has one fewer digit than the output, so its
opposite pair is completed one radial layer after its low digit arrives.
"""

    def __init__(self, predecessor, *, max_padding_states=50000, max_padding_seconds=10):
        if not predecessor.complete:
            raise ValueError("the predecessor language must be complete")
        if max_padding_states < 1 or max_padding_seconds <= 0:
            raise ValueError("positive padding-closure caps required")
        self.predecessor = predecessor
        self.base = predecessor.base
        self.depth = predecessor.depth+1
        self.maximum_padding_states = max_padding_states
        self.maximum_padding_seconds = max_padding_seconds
        started = time.monotonic()
        pending = deque([None])
        depths = {None: 0}
        edges = {}
        stop_reason = None
        while pending:
            if len(depths) > max_padding_states or time.monotonic()-started > max_padding_seconds:
                stop_reason = "state_limit" if len(depths) > max_padding_states else "time_limit"
                break
            source = pending.popleft()
            targets = tuple(sorted(self.raw_next(self.base-1, source), key=repr))
            edges[source] = targets
            for target in targets:
                if target not in depths:
                    depths[target] = depths[source]+1
                    pending.append(target)
        self.complete = stop_reason is None
        self.stop_reason = stop_reason
        self.padding_depths = depths
        self.padding_edges = edges
        self.padding_seconds = time.monotonic()-started
        self.padding_bound = max(depths.values()) if self.complete else None
        self.initial = (1, 0, frozenset(depths)) if self.complete else None

    def raw_next(self, intermediate_sum, source):
        """Every next raw state for the supplied second-layer pair sum."""
        base = self.base
        if source is None:
            for digit in range(base):
                left, z_low = divmod(digit+base-1, base)
                for right in (0, 1):
                    z_high = digit+right-1
                    if 0 <= z_high < base and z_low+z_high == intermediate_sum:
                        yield digit, left, right, self.predecessor.initial
            return
        delayed, left, right, old_state = source
        options = first_addition_sums(base, intermediate_sum, left, right)
        if not options:
            return
        for high in self.predecessor.high_options(delayed, old_state):
            next_state = self.predecessor.step(delayed, high, old_state)
            if next_state is None:
                continue
            for pair_sum, next_left, next_right in options:
                low = pair_sum-high
                if 0 <= low < base:
                    yield low, next_left, next_right, next_state

    def step(self, low, high, state):
        if not self.complete:
            raise RuntimeError("incomplete padding closure cannot decide membership")
        left, right, subset = state
        second = image_carry_step(self.base, low, high, (left, right))
        if second is None:
            return None
        next_left, next_right = second[0]
        pair_sum = low-left+self.base*next_left
        following = frozenset(target for source in subset
                              for target in self.raw_next(pair_sum, source))
        return (next_left, next_right, following) if following else None

    def center(self, digit, state):
        if not self.complete:
            raise RuntimeError("incomplete padding closure cannot decide membership")
        left, right, subset = state
        base = self.base
        if digit is None:
            if left != right:
                return False
            return any(source is not None and source[1] == source[2]
                       and self.predecessor.center(source[0], source[3]) for source in subset)
        for source in subset:
            if source is None:
                if base == 2 and digit == 1 and self.predecessor.center(None, self.predecessor.initial):
                    return True
                continue
            delayed, first_left, first_right, input_state = source
            for high in self.predecessor.high_options(delayed, input_state):
                next_state = self.predecessor.step(delayed, high, input_state)
                if next_state is None or not self.predecessor.center(None, next_state):
                    continue
                middle = 2*high+first_left-base*first_right
                if 0 <= middle < base and 2*middle+left-base*right == digit:
                    return True
        return False

    def high_options(self, low, state):
        return tuple(high for high, _ in allowed_image_high_digits(self.base, low, state[:2]))


def language_contains(language, value, width):
    if isinstance(width, bool) or not isinstance(width, int) or width < 0:
        raise ValueError("a nonnegative integer width is required")
    if isinstance(value, bool) or not isinstance(value, int) or not 0 <= value < language.base**width:
        raise ValueError("value must fit the fixed width")
    if not language.complete:
        raise RuntimeError("incomplete language cannot decide membership")
    digits = []
    for _ in range(width):
        value, digit = divmod(value, language.base)
        digits.append(digit)
    state = language.initial
    for depth in range(width//2):
        state = language.step(digits[depth], digits[-1-depth], state)
        if state is None:
            return False
    return language.center(digits[width//2] if width % 2 else None, state)


def closure_summary(language):
    return {"base": language.base, "predecessor_depth": language.depth,
            "complete_padding_closure": language.complete, "stop_reason": language.stop_reason,
            "padding_states_discovered": len(language.padding_depths),
            "padding_states_expanded": len(language.padding_edges),
            "padding_edges": sum(map(len, language.padding_edges.values())),
            "maximum_shortest_padding_depth": language.padding_bound,
            "maximum_padding_states_requested": language.maximum_padding_states,
            "maximum_padding_seconds_requested": language.maximum_padding_seconds,
            "elapsed_padding_seconds": language.padding_seconds,
            "budget_scope": "checked between complete raw-state expansions"}
