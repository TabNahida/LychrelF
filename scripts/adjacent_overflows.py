"""Exact affine certificate for two and three consecutive overflows.

The variable L is a power of two, L >= 128. A rejected ambiguous sign,
coefficient or divisibility case stops the proof. See outer-residue-obstructions.md.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

MINIMUM = 128


@dataclass(frozen=True, order=True)
class Line:
    slope: Fraction
    constant: Fraction

    def __add__(self, other):
        if isinstance(other, Line):
            return Line(self.slope+other.slope, self.constant+other.constant)
        return Line(self.slope, self.constant+other)

    __radd__ = __add__

    def __neg__(self):
        return Line(-self.slope, -self.constant)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, k):
        return Line(self.slope*k, self.constant*k)

    __rmul__ = __mul__

    def __truediv__(self, d):
        return self*Fraction(1, d)

    def at(self, size):
        return self.slope*size+self.constant

    def coefficients(self):
        if self.slope.denominator != 1 or self.constant.denominator != 1:
            raise ArithmeticError("nonintegral cut coefficient")
        return [int(self.slope), int(self.constant)]


L = Line(Fraction(1), Fraction(0))
ZERO = 0*L


def nonnegative(x):
    """Decide a sign throughout the entire parameter domain."""
    if not isinstance(x, Line):
        return x >= 0
    if x.slope >= 0 and x.at(MINIMUM) >= 0:
        return True
    if x.slope <= 0 and x.at(MINIMUM) < 0:
        return False
    raise ArithmeticError(("sign may change in the proof domain", x))


def power_family(K):
    if K.slope == 0:
        if K.constant.denominator != 1:
            return False
        z = int(K.constant)
        return z > 0 and z & (z-1) == 0
    if K.slope not in (1, Fraction(1, 2)):
        raise ArithmeticError(("power test needs another case", K))
    if not K.constant:
        return True
    if abs(K.constant)*2 >= K.slope*MINIMUM:
        raise ArithmeticError("cannot certify a fixed gap between powers")
    return False


def suffix_bits(x):
    """Number of low bits left after a homogeneous binary prefix."""
    a, c = x.coefficients()
    if a == 0 and c >= 0:
        return c.bit_length()
    if a == 1 and c < 0:
        return (-1-c).bit_length()
    raise ArithmeticError(("unrecognized packed bits", x))


def complement(n, state):
    low, high, pairs = state
    return L-1-low, L-1-high, tuple((1-c, n-1-z) for c, z in pairs)


def successors(t, state):
    n = t*(L-1)
    if state[1].slope:
        for row in normalized(t, complement(n, state)):
            yield complement(n, row)
    else:
        yield from normalized(t, state)


def normalized(t, state):
    """Normalize by complementation so the long high prefix is all zeros."""
    n = t*(L-1)
    b = n+1
    a, h, pairs = state
    r = max(suffix_bits(a), suffix_bits(h))
    P = 1 << r
    if P*2 > MINIMUM or h.slope:
        raise ArithmeticError("unverified prefix")
    al, hl = int(a.constant)%P, int(h.constant)
    alpha = int(a.slope)

    def trace(q, T, fs):
        """Replay the r short rows and all overflowing rows by digit inequalities."""
        low = 0
        for i in reversed(range(r)):
            x = q+((al >> i) & 1)
            y = q+((T >> i) & 1)-b*((hl >> i) & 1)
            if not nonnegative(y) or not nonnegative(n-y):
                return None
            c = int(nonnegative(x-b))
            q = x-b*c+y
            low = 2*low+c
        out = []
        for (a0, z), f in zip(pairs, fs, strict=True):
            x, y, Z = q+a0, z+f, q-b*f
            if not all(nonnegative(v) for v in (Z+1, n-Z, y, n-y)):
                return None
            c = int(nonnegative(x-b))
            q = x-b*c+y
            out.append((c, Z))
        return q, low, tuple(out)

    for fs in product((0, 1), repeat=len(pairs)):
        if not all(nonnegative(z+f) and nonnegative(n-z-f)
                   for (_, z), f in zip(pairs, fs, strict=True)):
            continue

        # In a prefix with equal outgoing bits both are zero. Guess the
        # new low suffix A and the sum k of the new overflow low bits.
        tail = sum(c+z+f for (c, z), f in zip(pairs, fs, strict=True))
        for k, A in product(range(len(pairs)+1), range(P)):
            v = b*(A+h.constant+k)-a-tail
            corr = v.constant+v.slope
            if abs(corr) >= MINIMUM-1 or v.slope.denominator != 1:
                raise ArithmeticError(("quotient needs another case", v))
            for q0 in (int(v.slope), int(v.slope)-1):
                H = v-(L-1)*q0
                if not nonnegative(H) or not nonnegative(L-1-H) or q0 < 0:
                    continue
                T = H.coefficients()[1]%P
                q = (L*(q0+alpha)+H-T)/P-alpha
                if not nonnegative(q) or not nonnegative(2*n-q):
                    continue
                answer = trace(q, T, fs)
                if answer:
                    last, low, out = answer
                    if low != A or sum(c for c, _ in out) != k:
                        continue
                    if last != ZERO+q0:
                        raise ArithmeticError("closure identity not established")
                    yield ZERO+A, H, out

        # Otherwise the first unequal outputs in the long prefix occur
        # at sum n. For the rest of the prefix the sum remains n.
        if not alpha:
            continue
        for T in range(P):
            answer = trace(n, T, fs)
            if answer:
                first, low, out = answer
                K = (first+t)/t
                if not nonnegative(K-2*P) or not nonnegative(L-K) or not power_family(K):
                    continue
                yield K-P+low, (t-1)*(L-K)+T, out


def describe(state):
    a, h, pairs = state
    return [a.coefficients(), h.coefficients(), [[c, z.coefficients()] for c, z in pairs]]


def layers(t):
    if t not in (1, 2):
        raise ValueError("multiplier must be one or two")
    n = t*(L-1)
    exterior = (((1, n-1),) if t == 1 else ())+((0, ZERO-1), (1, ZERO))
    current = {(ZERO, L-2, exterior)}
    result = []
    while current:
        if len(result) == 8:
            raise ArithmeticError("unresolved symbolic frontier")
        result.append(current)
        current = {row for state in current for row in successors(t, state)}
    return result+[set()]
