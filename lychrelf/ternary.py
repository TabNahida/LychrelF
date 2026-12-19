"""Ordinary ternary Lychrel numbers indexed by finite words.

All digit strings are most significant first. Each nonzero code letter
wraps the core in two 22-trit blocks. See docs/ternary-lychrel.md.
"""

from functools import cache


CORE = "002121001002222112121002222210011021211201001222221102122020001010012020"
LEFT = "1022102"
RIGHT = "2201000"
TILES = (("0", "2"),
         ("0021210010021212210202", "2201012212201010012020"),
         ("0010100120111012212200", "2221212210211121001002"))
GROWTH = "00111" * 4
CARRIES = "11010" * 4


def step(word):
    """Add by columns, including the final carry exactly once."""
    carry = 0
    result = []
    for x, y in zip(word, reversed(word)):
        carry, digit = divmod(int(x) + int(y) + carry, 3)
        result.append(str(digit))
    if carry:
        result.append(str(carry))
    return "".join(reversed(result))


@cache
def phases():
    """Reconstruct phase words from the empty and single-letter inputs."""
    base = LEFT + CORE + RIGHT
    trials = [LEFT + l + CORE + r + RIGHT for l, r in TILES]
    result = []
    for i in range(20):
        padding, parity = divmod(GROWTH[:i].count("1"), 2)
        cut = len(LEFT) + padding
        tiles = []
        core = base[cut:-cut]
        if len(core) != len(CORE) + parity:
            raise ValueError("wrong core length")
        for word, (x, _) in zip(trials, TILES):
            stop = cut + len(x)
            if (word[stop:-stop] != core or word[:cut] != base[:cut]
                    or word[-cut:] != base[-cut:]):
                raise ValueError(f"wrong block boundary at phase {i}")
            tiles.append((word[cut:stop], word[-stop:-cut]))
        result.append(((base[:7], base[-7:]), core, tuple(tiles)))
        base = step(base)
        trials = [step(w) for w in trials]
    return tuple(result)


def orbit_key(code="", k=0):
    if any(s not in "012" for s in code):
        raise ValueError("the code alphabet is 012")
    if type(k) is not int or k < 0:
        raise ValueError("k must be a nonnegative integer")
    reduced = code.lstrip("0")
    return reduced, (k + len(code) - len(reduced)) % 6


def phase(code="", k=0, time=0):
    """Evaluate the word after time additions directly."""
    orbit_key(code, k)
    if type(time) is not int or time < 0:
        raise ValueError("time must be a nonnegative integer")
    periods, i = divmod(time, 20)
    n = k + 6 * periods + GROWTH[:i].count("1") // 2
    (x, y), core, tiles = phases()[i]
    left = "".join(tiles[int(s)][0] for s in code)
    right = "".join(tiles[int(s)][1] for s in reversed(code))
    a, d = tiles[0]
    return x + n*a + left + core + right + n*d + y
