"""Exact finite-center certificates for zero through three waiting loops."""
from collections import deque
from functools import lru_cache
from itertools import product
import hashlib
import json


def reverse(value, width):
    return int(format(value, f"0{width}b")[::-1], 2) if width else 0


def operations(gap):
    if type(gap) is not int or gap not in range(4):
        raise ValueError("the certified gap must be zero through three")
    return (("L", 1), ("F", 0), ("L", 1), ("P", 1)) + (
        ("L", 0), ("P", 1)) * gap + (("L", 0), ("R", 1), ("Z", 0), ("F", 0))


def direct(value, width, gap):
    for op, alpha in operations(gap):
        modulus = 1 << width
        total = value + reverse(value, width) + alpha
        if (op in ("L", "R") and total < modulus) or (op in ("P", "Z") and total >= modulus):
            return None
        value = total + (modulus if op == "P" else -modulus if op in ("L", "R") else 0)
        width += op in ("F", "P", "R")
    return value, width


def pack(values):
    return sum(bit << i for i, bit in enumerate(values))


class TemporalGraph:
    def __init__(self, gap):
        self.gap = gap
        self.ops = operations(gap)
        self.grows = tuple(op in ("F", "P", "R") for op, _ in self.ops)
        # Bounded row caching is an optimization, not part of the proof.
        self.edges = lru_cache(maxsize=8192)(self._edges)

    def initials(self):
        result = []
        for first, last in product((0, 1), repeat=2):
            high = [int(op in ("L", "R")) for op, _ in self.ops]
            high[1], high[-1] = first, last
            memory = [high[i] if op == "F" else int(op == "P") for i, (op, _) in enumerate(self.ops)]
            result.append((pack(alpha for _, alpha in self.ops), pack(high), pack(memory)))
        return tuple(result)

    def _edges(self, state, pair=None):
        c, d, memory = state
        pairs = (pair,) if pair is not None else product((0, 1), repeat=2)
        pending = [(0, low, high, 0, 0, 0) for low, high in pairs]
        result = set()
        while pending:
            phase, low, high, nc, nd, nm = pending.pop()
            if phase == len(self.ops):
                result.add(((nc, nd, nm), (low, high)))
                continue
            carry, digit = divmod(low + high + (c >> phase & 1), 2)
            for inward in (0, 1):
                high_digit = low + high + inward - 2 * (d >> phase & 1)
                if high_digit in (0, 1):
                    pending.append((phase + 1, digit,
                        (memory >> phase & 1) if self.grows[phase] else high_digit,
                        nc | carry << phase, nd | inward << phase,
                        nm | (high_digit << phase if self.grows[phase] else 0)))
        return tuple(sorted(result))

    def center(self, state, width, value):
        c, d, memory = state
        for phase in range(len(self.ops)):
            total = value + reverse(value, width) + (c >> phase & 1)
            if total >> width != (d >> phase & 1):
                return False
            value = total % (1 << width)
            if self.grows[phase]:
                value += (memory >> phase & 1) << width
                width += 1
        return True

    def center_mask(self, state):
        return sum(int(self.center(state, n, x)) << i
                   for i, (n, x) in enumerate(((0, 0), (1, 0), (1, 1))))

    def recognizes(self, value, width):
        states = set(self.initials())
        for depth in range(width // 2):
            pair = (value >> depth & 1, value >> (width - 1 - depth) & 1)
            states = {target for s in states for target, _ in self.edges(s, pair)}
        n = width % 2
        return any(self.center(s, n, value >> (width // 2) & 1 if n else 0) for s in states)

    def certificate(self, retained_cap=100000):
        front = {(s, False) for s in self.initials()}
        sizes = []
        for _ in range(3):
            front = {(t, bad or pair != (0, 0)) for s, bad in front for t, pair in self.edges(s)}
            sizes.append(len(front))
        roots = {s for s, bad in front if bad}
        live, queue = set(), deque()
        dead_checks = 0

        def add(state):
            nonlocal dead_checks
            if state in live:
                return
            if not self.edges(state) and not self.center_mask(state):
                dead_checks += 1
                return
            live.add(state)
            queue.append(state)
            if len(live) > retained_cap:
                raise RuntimeError("retained nondead-state cap exceeded; no certificate")

        for s in sorted(roots):
            add(s)
        graph = {}
        while queue:
            state = queue.popleft()
            assert not self.center_mask(state), (self.gap, state)
            targets = tuple(sorted({t for t, _ in self.edges(state)}))
            graph[state] = targets
            for target in targets:
                add(target)
        states = sorted(live)
        index = {state: i for i, state in enumerate(states)}
        rows = [[index[t] for t in graph[s] if t in index] for s in states]
        raw_rows = hashlib.sha256()
        for s in states:
            raw_rows.update((json.dumps([s, graph[s]], separators=(",", ":")) + "\n").encode())
        small = [[n, x, *direct(x, n, self.gap)] for n in range(6) for x in range(1 << n)
                 if direct(x, n, self.gap) is not None]
        assert all(n >= 6 and x & 7 == 0 and x < 1 << (n - 3) for _, _, x, n in small)
        return {"gap": self.gap, "complete": True, "first_three_counts": sizes,
                "bad_frontier": len(roots), "retained_state_cap": retained_cap,
                "row_cache_entries": 8192, "states": states, "successors": rows,
                "root_indices": sorted(index[s] for s in roots if s in index),
                "raw_successor_count": sum(map(len, graph.values())),
                "dead_leaf_checks_with_repetition": dead_checks,
                "raw_rows_digest": raw_rows.hexdigest(),
                "accepted_center_tests": 0, "small_input_completions": small}
