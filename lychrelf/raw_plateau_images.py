"""Exact fixed-depth images of consecutive raw last-digit-one plateau maps.

There is no normalization or padding saturation in these languages.
The initial None state is distinct from every interior folded state.
"""

from collections import deque
from functools import lru_cache
import time

from .core_exact_image import exact_image_center, exact_image_step
from .core_image_language import allowed_image_high_digits
from .repeated_core_images import NextCoreImageLanguage


class FirstRawPlateauImage:
    def __init__(self, base):
        if isinstance(base, bool) or not isinstance(base, int) or base < 3:
            raise ValueError("an integer base at least three is required")
        self.base, self.depth, self.complete, self.initial = base, 1, True, None
        self.step = lru_cache(None)(self._step)
        self.center = lru_cache(None)(self._center)
        self.high_options = lru_cache(None)(self._high_options)

    def _step(self, low, high, state):
        if state is None:
            if low != 1:
                return None
            # Unsaturated first-layer state (1,0). The low-one outer
            # pair forces the padded input's high digit to be zero.
            return exact_image_step(self.base, low, high, (1, 0, 4))
        return exact_image_step(self.base, low, high, state)

    def _center(self, digit, state):
        return state is not None and exact_image_center(self.base, digit, state)

    def _high_options(self, low, state):
        if state is None:
            return (0, 1) if low == 1 else ()
        return tuple(high for high, _ in allowed_image_high_digits(self.base, low, state[:2]))


class NextRawPlateauImage:
    def __init__(self, predecessor):
        self.base, self.depth = predecessor.base, predecessor.depth+1
        self.complete, self.initial, self.predecessor = True, None, predecessor
        raw = NextCoreImageLanguage.__new__(NextCoreImageLanguage)
        raw.base, raw.depth, raw.predecessor, raw.complete = self.base, self.depth, predecessor, True
        original = raw.raw_next
        raw.raw_next = lru_cache(None)(lambda total, source: tuple(original(total, source)))
        self.transducer = raw
        self.step = lru_cache(None)(self._step)
        self.center = lru_cache(None)(self._center)
        self.high_options = lru_cache(None)(self._high_options)

    def _step(self, low, high, state):
        if state is None:
            if low != 1:
                return None
            state = (1, 0, frozenset({None}))
        return self.transducer.step(low, high, state)

    def _center(self, digit, state):
        return state is not None and self.transducer.center(digit, state)

    def _high_options(self, low, state):
        if state is None:
            return (0, 1) if low == 1 else ()
        return self.transducer.high_options(low, state)


def raw_plateau_language(base, depth):
    if isinstance(depth, bool) or not isinstance(depth, int) or depth < 1:
        raise ValueError("a positive integer predecessor depth is required")
    language = FirstRawPlateauImage(base)
    for _ in range(depth-1):
        language = NextRawPlateauImage(language)
    return language


def contains_digits(language, word):
    state = language.initial
    for i in range(len(word)//2):
        state = language.step(word[i], word[-1-i], state)
        if state is None:
            return False
    return language.center(word[len(word)//2] if len(word) % 2 else None, state)


def critical_prefix_graph(language, *, maximum_states=50000, maximum_seconds=30):
    """All critical inner prefixes after the stable compressed boundary.

One edge imposes s_i=b-1 for the next inner opposite sum. The graph
is complete only if every reachable state has been fully expanded.
"""
    base = language.base
    if base < 6 or maximum_states < 1 or maximum_seconds <= 0:
        raise ValueError("base >=6 and positive exploration caps required")
    outer = language.step(1, 1, language.initial)
    initial = []
    if outer is not None:
        for high in language.high_options(base-4, outer):
            state = language.step(base-4, high, outer)
            if state is not None:
                initial.append((high, state))
    states = list(dict.fromkeys(initial))
    index = {state: i for i, state in enumerate(states)}
    queue, edges = deque(states), {}
    started, stop = time.monotonic(), None
    while queue:
        if len(states) > maximum_states or time.monotonic()-started > maximum_seconds:
            stop = "state_limit" if len(states) > maximum_states else "time_limit"
            break
        previous, state = source = queue.popleft()
        low, outgoing = base-1-previous, []
        for high in language.high_options(low, state):
            following = language.step(low, high, state)
            if following is None:
                continue
            target = (high, following)
            if target not in index:
                index[target] = len(states)
                states.append(target)
                queue.append(target)
            outgoing.append((low, high, index[target]))
        edges[index[source]] = outgoing
    summary = {"base": base, "raw_predecessor_depth": language.depth,
               "complete": stop is None, "stop_reason": stop,
               "states": len(states), "expanded_states": len(edges),
               "edges": sum(map(len, edges.values())),
               "maximum_states_requested": maximum_states,
               "maximum_seconds_requested": maximum_seconds,
               "elapsed_seconds": time.monotonic()-started}
    initial_ids = [index[state] for state in initial]
    if stop is None:
        indegree, distance = [0]*len(states), [0]*len(states)
        for outgoing in edges.values():
            for _, _, target in outgoing:
                indegree[target] += 1
        pending = deque(i for i, degree in enumerate(indegree) if degree == 0)
        ordered = []
        while pending:
            source = pending.popleft()
            ordered.append(source)
            for _, _, target in edges[source]:
                distance[target] = max(distance[target], distance[source]+1)
                indegree[target] -= 1
                if not indegree[target]:
                    pending.append(target)
        acyclic = len(ordered) == len(states)
        summary["acyclic"] = acyclic
        summary["maximum_critical_edges"] = max(distance, default=0) if acyclic else None
        summary["first_decisive_inner_depth_bound"] = max(distance, default=0)+1 if acyclic else None
    return {"summary": summary, "states": states, "initial_states": initial_ids, "edges": edges}


def one_predecessor_family(base, repetitions, drive):
    """All-even-base explicit words with arbitrarily deep entering carries.

Return (raw predecessor, current word), both least significant first.
This establishes one consecutive plateau predecessor, not seed reachability.
"""
    if base < 6 or base % 2 or repetitions < 0 or drive not in (0, 1):
        raise ValueError("an even base >=6, nonnegative repetition count, and drive bit required")
    q = base//2
    predecessor = ([1, 0]+[2, 0]*repetitions+[2*drive, q, base-1]
                   +[base-3, base-1]*repetitions+[base-3])
    pairs = [(1, 1), (base-4, base-4)]+[(3, 3), (base-4, base-4)]*repetitions
    pairs += [(0, base-1)] if drive == 0 else [(4, 3)]
    current = [low for low, _ in pairs]+[drive+1]+[high for _, high in reversed(pairs)]
    return predecessor, current
