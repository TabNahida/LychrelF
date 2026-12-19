"""Complete exterior graphs for binary pulse languages with arbitrary gaps.

A denotes an ordinary pair of steps 01 and D denotes a pair 11. A macro
edge D^r A^+ allows every positive gap length, including paths through an
arbitrarily long A-cycle. Reachability is exhausted, never depth-capped.
"""

from collections import deque
from functools import lru_cache

from .binary_overflow_schedule import component_certificate
from .exterior_block_lift import block_transition


def pair_engine(width):
    @lru_cache(None)
    def pair(state, first_delta):
        result = set()
        for h0 in (0, 1):
            _, middle, delta, _ = block_transition(2, width, state, h0)
            if delta != first_delta:
                continue
            for h1 in (0, 1):
                _, target, delta, _ = block_transition(2, width, middle, h1)
                if delta == 1:
                    result.add(target)
        return frozenset(result)
    return pair


def pulse_layer(width, candidates, runs):
    """Compute all macro edges between the supplied pulse vertices."""
    pair = pair_engine(width)
    index = {state: position for position, state in enumerate(candidates)}
    closures, edges = [], []
    for source, state in enumerate(candidates):
        for run in runs:
            after_d = {state}
            for _ in range(run):
                after_d = {target for middle in after_d for target in pair(middle, 1)}
            reached = {target for middle in after_d for target in pair(middle, 0)}
            pending = deque(sorted(reached))
            while pending:
                for target in pair(pending.popleft(), 0):
                    if target not in reached:
                        reached.add(target)
                        pending.append(target)
            closures.append({"source": source, "D_run": run,
                             "after_D": sorted(after_d), "A_positive_closure": sorted(reached)})
            edges.extend((source, index[target], run) for target in reached if target in index)
    edges.sort()
    components, ranks, retained, _ = component_certificate(len(candidates), edges)
    return {"width": width, "states": candidates, "closures": closures, "edges": edges,
            "components": components, "component_ranks": ranks, "retained_indices": retained}


def pulse_language_lifts(runs, *, maximum_width=7):
    """Preserve every cyclic macro path, with no restriction on cycle length."""
    runs = tuple(sorted(set(runs)))
    if not runs or any(not isinstance(run, int) or run < 0 for run in runs):
        raise ValueError("nonnegative integral run lengths are required")
    if maximum_width < 3:
        raise ValueError("the complete seed has width three")
    previous, layers = [], []
    for width in range(3, maximum_width+1):
        if width == 3:
            candidates = [(x, y) for x in range(0, 8, 2) for y in range(4, 8)]
        else:
            candidates = sorted((x+a*(1 << (width-1)), 2*y+z)
                                for x, y in previous for a in (0, 1) for z in (0, 1))
        layer = pulse_layer(width, candidates, runs)
        layers.append(layer)
        previous = [candidates[i] for i in layer["retained_indices"]]
        if not previous:
            break
    return {"D_runs": runs, "maximum_width": maximum_width,
            "status": "empty_recurrent_core" if not previous else "nonempty_at_width_limit",
            "gap_language": "All positive powers A^k, k >= 1, by complete reachability closure.",
            "layers": layers}


def finite_word_witness(width, source, target, word):
    """Return a carry-labelled witness for a specified finite local word."""
    paths = {source: []}
    for expected_delta in word:
        following = {}
        for state, path in sorted(paths.items()):
            for carry in (0, 1):
                _, next_state, delta, _ = block_transition(2, width, state, carry)
                if delta == expected_delta and next_state not in following:
                    following[next_state] = path+[{
                        "source": state, "target": next_state,
                        "overflow": delta, "incoming_high_carry": carry}]
        paths = following
    if target not in paths:
        raise ValueError("the requested local witness does not exist")
    return paths[target]
