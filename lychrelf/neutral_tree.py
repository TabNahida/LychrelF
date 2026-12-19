"""The carry graph of m ordinary steps into complementary digit pairs.

Read a strip from both ends toward the center. At a cut the two
integer bit masks are (equal, low). Time zero is the least significant
bit. See docs/power-of-two-preimages.md for the binomial tree proof.
"""

from .powers import power_of_two_family


def _validate(base, steps):
    if (not isinstance(base, int) or not isinstance(steps, int) or base < 2
            or steps < 1 or base % (1 << steps)):
        raise ValueError("steps must be positive and 2**steps must divide the base")


def label(base, low, t):
    """Initial pair sum from the next low mask and active time length."""
    signed = 0
    for i in range(t):
        signed = 2*signed + 2*((low >> i) & 1) - 1
    return base-1 + signed*(base >> t)


def moves(base, steps, state, *, backwards=False):
    """Yield (adjacent state, initial sum, ordered splits) in order of t."""
    _validate(base, steps)
    equal, low = state
    if not 0 <= equal < 1 << steps or not 0 <= low < 1 << steps:
        raise ValueError("invalid carry mask")
    for t in range(equal.bit_length(), steps+1):
        other = ((1 << t)-1) ^ equal
        neighbor = low ^ (equal if backwards else other)
        q = label(base, low if backwards else neighbor, t)
        yield (other, neighbor), q, base-abs(base-1-q)


def counts(base, pairs):
    """Return exact root counts for strip lengths 0 through pairs.

    Compute backwards from the accepting state, storing only nonzero
    entries. There can be base**2 states at a layer.
    """
    return [layer.get((0, 0), 0) for layer in _layers(base, pairs)]


def _layers(base, pairs):
    if not isinstance(base, int) or base < 2 or base & (base-1):
        raise ValueError("base must be a power of two")
    if not isinstance(pairs, int) or pairs < 0:
        raise ValueError("the number of pairs must be nonnegative")
    steps = base.bit_length()-1
    layer = {(0, 0): 1}
    yield layer
    for _ in range(pairs):
        prev = {}
        for state, n in layer.items():
            for src, _, ways in moves(base, steps, state, backwards=True):
                prev[src] = prev.get(src, 0)+ways*n
        yield prev
        layer = prev


def unrank(base, pairs, index, *, even=False):
    """Most-significant-first digits of a proved seed with the requested index.

    Length is 9+2*pairs, or 10+2*pairs for even=True. Order by active
    time length, high digit and then the remaining rank at each pair.
    """
    layers = list(_layers(base, pairs))
    state = (0, 0)
    if not isinstance(index, int) or not 0 <= index < layers[-1][state]:
        raise IndexError("index outside this length's constructed range")
    m = base.bit_length()-1
    fixed = power_of_two_family(base, 2)[m+1 if even else 0][::-1]
    left, right = [], []
    for depth in range(pairs-1, -1, -1):
        for dest, q, ways in moves(base, m, state):
            n = layers[depth].get(dest, 0)
            if index >= ways*n:
                index -= ways*n
                continue
            digit, index = divmod(index, n)
            high = max(0, q-base+1)+digit
            left.append(high)
            right.append(q-high)
            state = dest
            break
        else:
            raise ArithmeticError("inconsistent backward counts")
    if index or state != (0, 0):
        raise ArithmeticError("missing root return")
    return (*fixed[:2], *left, *fixed[2:-2], *reversed(right), *fixed[-2:])
