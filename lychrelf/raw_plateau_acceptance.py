"""Language-preserving removal of impossible delayed predecessor branches.

This is a sufficient emptiness test, not a complete coaccessibility solver.
Every recursive query decreases the raw predecessor depth. A surviving
state is not asserted to possess an accepted finite completion.
"""

from functools import lru_cache

from .raw_plateau_images import raw_plateau_language


DEAD = False  # Distinct from None, the valid unstarted-language sentinel.


class PrunedRawPlateauImage:
    def __init__(self, base, depth):
        self.original = raw_plateau_language(base, depth)
        self.base, self.depth = base, depth
        self.initial, self.complete = None, True
        self.languages = {}
        language = self.original
        while True:
            self.languages[language.depth] = language
            if language.depth == 1:
                break
            language = language.predecessor
        self.reduction_records = {}
        self.reduce_state = lru_cache(None)(self._reduce_state)
        self.step = lru_cache(None)(self._step)

    def _reduce_state(self, depth, state):
        if state is None or depth == 1:
            result = state
        else:
            left, right, subset = state
            predecessor, retained = self.languages[depth-1], set()
            for source in subset:
                if source is None:
                    retained.add(source)
                    continue
                delayed, first_left, first_right, old_child = source
                child = self.reduce_state(depth-1, old_child)
                if child is DEAD:
                    continue
                possible = predecessor.center(delayed, child)
                if not possible:
                    for high in predecessor.high_options(delayed, child):
                        target = predecessor.step(delayed, high, child)
                        if target is not None and self.reduce_state(depth-1, target) is not DEAD:
                            possible = True
                            break
                if possible:
                    retained.add((delayed, first_left, first_right, child))
            result = (left, right, frozenset(retained)) if retained else DEAD
        self.reduction_records[(depth, state)] = result
        return result

    def _step(self, low, high, state):
        target = self.original.step(low, high, state)
        if target is None:
            return None
        target = self.reduce_state(self.depth, target)
        return None if target is DEAD else target

    def center(self, digit, state):
        return self.original.center(digit, state)

    def high_options(self, low, state):
        return self.original.high_options(low, state)
