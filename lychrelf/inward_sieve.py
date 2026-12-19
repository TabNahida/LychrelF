"""Necessary inward tests for multiple overflows. See docs/multiple-overflow-density.md.

All vectors are indexed by the receiving group. Coordinates of real
points are integer numerators with one shared positive denominator.
"""
from itertools import product
from math import gcd


def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def scale(c, x):
    return tuple(c*a for a in x)


def times(vector_map, x, power):
    for _ in range(power):
        x = vector_map(x)
    return x


class InwardSieve:
    """The determinant-radix test for gaps of ordinary steps between overflows."""

    def __init__(self, gaps):
        self.gaps = tuple(gaps)
        self.g = len(self.gaps)
        if self.g < 2 or any(type(s) is not int or s < 1 for s in self.gaps):
            raise ValueError("at least two positive ordinary gaps required")
        if sum(self.gaps) <= self.g:
            raise ValueError("requires more ordinary steps than overflows")
        self.lengths = tuple(1 << i for i in self.gaps)
        self.L = 1 << sum(self.gaps)
        self.D = self.L-1
        self.ones = (1,)*self.g
        self.zeros = (0,)*self.g
        self.W = self.J(self.ones)
        if gcd(self.g*self.W[0], self.D) != 1:
            raise ValueError("the schedule fails the coprimality condition")

    def R(self, x):
        z = tuple(a*b for a, b in zip(self.lengths, x, strict=True))
        return z[-1:]+z[:-1]

    def Q(self, x):
        return sub(self.R(x), x)

    def J(self, x):
        v = x
        for _ in range(1, self.g):
            v = add(self.R(v), x)
        return v

    def divide(self, vector):
        """Return Q^-1 vector for integral quotients, or None."""
        v = self.J(vector)
        if any(x%self.D for x in v):
            return None
        return tuple(x//self.D for x in v)

    def points(self, x, den):
        """All D real successors of x/den, with their required symbols."""
        actual = self.R(x)
        n = self.J(scale(-1, actual))
        step = scale(den, self.W)
        out_den = den*self.D
        for _ in range(self.D):
            y = tuple(a%out_den for a in n)
            if 0 in y:
                raise ValueError("the real point hits a cube face")
            v = add(self.Q(y), scale(self.D, actual))
            if any(a%out_den for a in v):
                raise ArithmeticError("nonintegral symbol")
            yield y, tuple(a//out_den for a in v)
            n = add(n, step)

    def update(self, n, A, t, r):
        """One symbolic edge, with t and h already in receiving order."""
        h = tuple(a//2 for a in r)
        U = self.divide(sub(A, h))
        if U is None:
            return None
        return sub(add(scale(n, r), scale(2, h)), add(self.R(U), t)), h

    def children(self, n, x, den, A, t):
        """Try all ways of splitting A into Q U+h and all overflow bits."""
        for h in product(*(range(a) for a in self.lengths[-1:]+self.lengths[:-1])):
            U = self.divide(sub(A, h))
            if U is None:
                continue
            old = add(self.R(U), t)
            v = self.R(x)
            for C in product((0, 1), repeat=self.g):
                r = add(scale(2, h), C)
                y = self.J(sub(scale(den, r), v))
                if all(0 < a < self.D*den for a in y):
                    yield y, sub(add(scale(n, r), scale(2, h)), old), h, C

    def counts(self, n, depth):
        """Model populations after reading each low radix-D digit of n.

        The model is defined on all integers n including small residues.
        A zero count gives an exclusion only with the size guard in excludes().
        """
        if type(n) is not int or type(depth) is not int or depth < 0:
            raise ValueError("integer parameter and nonnegative depth required")
        nodes = [(self.W, scale(n, self.ones), self.zeros, self.ones)]
        counts = [1]
        den = self.D
        for _ in range(depth):
            nodes = [v for x, A, t, _ in nodes for v in self.children(n, x, den, A, t)]
            counts.append(len(nodes))
            den *= self.D
        return counts

    def excludes(self, base, depth):
        """Return True only for a proved exclusion. False leaves the case open."""
        if type(base) is not int or base < 2 or type(depth) is not int or depth < 1:
            raise ValueError("integer base >= 2 and positive depth required")
        n = base-1
        clearance = max(1, max(self.lengths)//2-2)
        if n <= self.D**(depth+1)*(5*2**depth-4+clearance):
            return False
        return self.counts(n % (self.D**depth), depth)[-1] == 0
