"""Evaluate ordinary orbits from closed walks of paired coefficient cuts.

Words are most-significant-first tuples of digits. This module performs
no graph enumeration. See docs/paired-orbits.md for the proof.
"""
from dataclasses import dataclass
from functools import cache

from . import base6, paired, ternary


def digits(word):
    return tuple(int(ch, 16) for ch in word)


def add(b, word):
    carry, out = 0, []
    for a, d in zip(word, reversed(word)):
        carry, z = divmod(a+d+carry, b)
        out.append(z)
    if carry:
        out.append(carry)
    return tuple(reversed(out))


@dataclass(frozen=True)
class Family:
    b: int
    bits: str
    carries: str
    width: int
    seed: tuple

    @property
    def growth(self):
        return self.bits.count("1")//2

    @property
    def period(self):
        return len(self.bits)

    @property
    def power(self):
        return self.b & (self.b-1) == 0

    def schedule(self, length):
        a, c = self.bits, self.carries
        if type(length) is not int or length < 1:
            raise ValueError("a positive strip period is required")
        if any((s[length % len(s):]+s[:length % len(s)]) != s for s in (a, c)):
            raise ValueError("boundary period mismatch")
        o, h = ((s*(length//len(s)+1))[:length] for s in (a, c))
        if o.count("1") % 2:
            raise ValueError("center parity does not close")
        return o, h

    @cache
    def frames(self):
        word, padding, w = self.seed, 0, self.width
        out = []
        for i, bit in enumerate(self.bits):
            hi = (self.b-1)*int(self.carries[i-1])
            lo = self.b-1-hi
            k = padding//2
            core = word[w+k:-w-k]
            x, y = word[:w], word[-w:]
            if (x == y[::-1] or len(core) != len(self.seed)-2*w + padding%2
                    or x+(hi,)*k+core+(lo,)*k+y != word):
                raise ArithmeticError("invalid phase decomposition")
            out.append((x, hi, core, lo, y))
            padding += int(bit)
            word = add(self.b, word)
        if word != self.phase((), self.period, frames=out):
            raise ArithmeticError("core return failed")
        return tuple(out)

    def phase(self, labels, time=0, *, frames=None):
        if type(time) is not int or time < 0:
            raise ValueError("time must be a nonnegative integer")
        cycles, i = divmod(time, self.period)
        k = cycles*self.growth + self.bits[:i].count("1")//2
        x, hi, core, lo, y = (self.frames() if frames is None else frames)[i]
        left = tuple(edge[time % len(edge)][0] for edge in labels)
        right = tuple(edge[time % len(edge)][1] for edge in reversed(labels))
        return x+(hi,)*k+left+core+right+(lo,)*k+y


def family(b):
    if type(b) is not int or b < 2:
        raise ValueError("invalid base")
    if not b & (b-1):
        bits = ("0"*(b.bit_length()-1)+"1")*2
        n = b-1
        return Family(b, bits, bits, 2, (1, 0, n, n, n, n-1, n, 0, 0, 0))
    if b == 3:
        return Family(3, ternary.GROWTH, ternary.CARRIES, 7, digits(ternary.phase()))
    if b == 6:
        return Family(6, "01"*6, "10"*6, 5, digits(base6.phase()))
    if b == 9:
        return Family(9, "00011"*2, "00001"*2, 46, digits(
            "1003831808242040786503876533237674306453652421"
            "878327573278"
            "0214346344713476623434578414607841133008227310"))
    if b == 11:
        return Family(11, "001"*2, "011"*2, 7, digits(
            "1246277" "A170352495681825A5026571A506181864A5143171" "0872542"))
    raise ValueError("choose a power of two or base 3, 6, 9 or 11")


def lift(state, m):
    """Lift a vertex of the 36-state base-four component to base 2**m."""
    if len(state) != 6 or type(m) is not int or m < 1:
        raise ValueError("bad lift parameters")
    a, b, (z, c), d, e, (h, t) = state
    diff = 2**m - 4
    return ((a,)*(m-1) + (b, (z+diff if z >= 2 else z, c))
            + (d,)*(m-1) + (e, (h, t-diff if t <= -2 else t)))


def edge_labels(b, modes, u, v):
    """Recover high/low digits from two consecutive cuts by exact division."""
    start = modes.index("L")
    a, d = u[start]
    initial = q = b-1 if d in (1, 1-b) else -b*a-d
    n = len(modes)
    if len(u) != n or len(v) != n:
        raise ValueError("wrong cut length")
    out = [None]*n
    for t in range(start, start+n):
        i = t % n
        a, d = u[i]
        A, D = v[i]
        high, h = divmod(q+b*a-A, b if modes[i] == "H" else 1)
        low, l = divmod(q+d-b*D, b if modes[i] == "L" else 1)
        if h or l or not (0 <= high < b and 0 <= low < b):
            raise ValueError("not an edge")
        out[(i+1) % n] = high, low
        q = high+low
    if q != initial:
        raise ValueError("open temporal walk")
    return tuple(out)


def path_labels(f, path):
    if not path or path[0] != path[-1]:
        raise ValueError("a closed path is required")
    bits, carries = f.schedule(len(path[0]))
    modes = paired.modes(bits, 0)
    if path[0] != paired.neutral(f.b, modes, carries):
        raise ValueError("wrong root")
    return tuple(edge_labels(f.b, modes, u, v) for u, v in zip(path, path[1:]))
