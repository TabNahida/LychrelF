"""Symbolic edge checks for the uniform orbit graph in bases 2**m."""
from dataclasses import dataclass

from lychrelf.orbit_blocks import edge_labels, family, lift
from lychrelf.paired import modes, neutral


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


@dataclass(frozen=True)
class Linear:
    # Constant and slope in k=(b-4)/4. We test every k>=0, including
    # values which do not arise from a power of two.
    value: int
    slope: int = 0

    def __add__(self, other):
        return Linear(self.value+other.value, self.slope+other.slope)

    def __sub__(self, other):
        return Linear(self.value-other.value, self.slope-other.slope)

    def nonnegative(self):
        return self.value >= 0 and self.slope >= 0

    def times_base(self):
        check(self.slope == 0, "nonlinear product")
        return Linear(4*self.value, 4*self.value)

    def divide_base(self):
        check(self.value == self.slope and not self.value % 4, "nonconstant quotient")
        return Linear(self.value//4)

    def digit(self):
        check(self.nonnegative() and (N-self).nonnegative(), "digit leaves the interval")


N = Linear(3, 4)


def symbolic(state):
    check(len(state) == 6, "template size")
    out = []
    for mode, (a, d) in zip("OOHOOL", state):
        check(a in ((-1, 0, 2, 3) if mode == "H" else (-1, 0)), "high template")
        check(d in ((-3, -2, 0, 1) if mode == "L" else (0, 1)), "low template")
        out.append((Linear(a, 4 if a >= 2 else 0), Linear(d, -4 if d <= -2 else 0)))
    return out


def transition(mode, q, before, after):
    a, d = before
    A, D = after
    x = (q+d).divide_base()-D if mode == "L" else q+d-D.times_base()
    y = (q-A).divide_base()+a if mode == "H" else q+a.times_base()-A
    x.digit()
    y.digit()
    return x+y


def all_exponents(u, v):
    """Check the whole temporal cycle at once for m>=2."""
    u, v = symbolic(u), symbolic(v)
    a, d = u[5]
    start = N if d.value in (1, -3) else Linear(0)-a.times_base()-d
    q = transition("L", start, u[5], v[5])
    for i in (0, 3):
        a, d = u[i]
        A, D = v[i]
        fixed = (D-a).times_base()-d+A
        delta = q-fixed
        check(delta.slope == 0, "nonconstant initial displacement")
        # The m-1 identical O steps start at q and end at
        # fixed+(b/2)*delta. Check the first and last INPUT sums.
        transition("O", q, u[i], v[i])
        last = fixed+Linear(delta.value, delta.value)
        q = transition("O", last, u[i], v[i])
        check(q == fixed+Linear(2*delta.value, 2*delta.value), "doubling formula")
        q = transition("O", q, u[i+1], v[i+1])
        if not i:
            q = transition("H", q, u[2], v[2])
    check(q == start, "temporal closure")


def verify(states, graph):
    check(len(set(states)) == len(graph) == 36 and sum(map(len, graph)) == 50,
          "template counts")
    for u, row in enumerate(graph):
        for v in row:
            all_exponents(states[u], states[v])
    for m in (1, 2, 3, 4, 5, 10, 64, 128):
        b = 1 << m
        vertices = [lift(s, m) for s in states]
        s = family(b)
        pattern = modes(s.bits, 0)
        check(len(set(vertices)) == len(vertices), "collapsed lift")
        check(vertices[0] == neutral(b, pattern, s.carries), "bad lifted root")
        for i, row in enumerate(graph):
            for j in row:
                edge_labels(b, pattern, vertices[i], vertices[j])
    return dict(vertices=36, edges=50, binary_direct=True, affine_from_exponent=2)
