"""Two arbitrary-word families for ordinary base-six reverse-and-add.

Strings here are fixed-width most-significant-first words. A code describes
paired insertions from the outside in. See docs/base6-orbits.md.
"""

from functools import cache


CORE = (
    "04400111401024535503154353100331002411005252201151"
    "10421523524550143051425514524012100453200042100153"
)
BLOCKS = (
    (("0", "5"), ("033", "533"), ("0220", "5522")),
    (("5", "0"), ("412", "304"), ("2515", "0143")),
    (("0", "5"), ("022", "522"), ("0033", "5335")),
    (("5", "0"), ("251", "143"), ("5412", "3040")),
)
ENDS = {
    "A": (("13343", "52443"), ("52212", "31214")) * 2,
    "B": (("133535", "003443"), ("522240", "543214"),
          ("133502", "025443"), ("522423", "235214")),
}
_FLIP = str.maketrans("012345", "543210")


def flip(word):
    return word.translate(_FLIP)


def add_columns(word, carry=0):
    """Return the output at the original width and the top carry."""
    out = []
    for low, high in zip(reversed(word), word):
        carry, digit = divmod(int(low) + int(high) + carry, 6)
        out.append(str(digit))
    return "".join(reversed(out)), carry


@cache
def cores():
    """Compute all twelve core words from a single length-100 word."""
    table = []
    word = CORE
    for i in range(12):
        table.append(word)
        word, carry = add_columns(word, 1 - i % 2)
        if carry != i % 2:
            raise ValueError("core outgoing carry")
        if i % 4 == 1:
            word = "0" + word
        elif i % 4 == 3:
            if not word.endswith("5"):
                raise ValueError("new right padding digit")
            word = word[:-1]
    if word != CORE:
        raise ValueError("core did not close")
    return tuple(table)


def phase(code="", k=0, step=0, family="A"):
    """Exact word after step additions, evaluated without iterating them."""
    if family not in ENDS or any(letter not in "012" for letter in code):
        raise ValueError("family A or B and a code over 012 are required")
    if not all(type(q) is int and q >= 0 for q in (k, step)):
        raise ValueError("k and step must be nonnegative integers")
    r = step % 4
    prefix, suffix = ENDS[family][r]
    n = k + step // 4
    (low, high), *_ = BLOCKS[r]
    left = low * n + "".join(BLOCKS[r][int(s)][0] for s in code)
    right = "".join(BLOCKS[r][int(s)][1] for s in reversed(code)) + high * n
    middle = left + cores()[step % 12] + right
    return prefix + (middle if family == "A" else flip(middle)) + suffix


def orbit_key(code="", k=0, family="A"):
    """Equality of these canonical keys is equivalent to eventual merger."""
    if family not in ENDS or any(s not in "012" for s in code):
        raise ValueError("invalid code or family")
    if type(k) is not int or k < 0:
        raise ValueError("k must be a nonnegative integer")
    reduced = code.lstrip("0")
    return family, reduced, (k + len(code) - len(reduced)) % 3


def coefficients(limit, *, preimages=False, orbits=False):
    """Counts by extra pairs, per family. The preimage factor for the empty
    code is omitted. For orbit counts use the shortest representative.
    """
    if preimages and orbits:
        raise ValueError("preimages can merge")
    weights = (6, 60, 360) if preimages else (1, 1, 1)
    counts = [1]
    for n in range(1, limit + 1):
        counts.append(sum(w * counts[n - j] for j, w in zip((1, 3, 4), weights)
                          if j <= n) - int(orbits and n == 3))
    return counts
