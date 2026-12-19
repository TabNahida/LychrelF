#!/usr/bin/env python3
"""Exact tests of the denominator and projected-residue argument at even periods."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import gcd, lcm
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.inward_sieve import add, sub, scale
from scripts.verify_multiple_overflow_density import check, columns

REPORT = ROOT / "results/two_overflow_density.json"
SIGNS = (1, -1)


def part(modulus, den):
    """Full prime powers in the modulus for primes present in den."""
    other = modulus
    while (factor := gcd(other, den)) > 1:
        other //= factor
    return modulus//other


def residue(x, modulus):
    return x.numerator*pow(x.denominator, -1, modulus)%modulus


class Pair:
    def __init__(self, gaps):
        if len(gaps) != 2 or min(gaps) <= 0 or sum(gaps)%2 or sum(gaps) <= 2:
            raise ValueError("need two ordinary gaps of positive even total above two")
        self.gaps = gaps
        self.a, self.b = (1 << j for j in gaps)
        self.q = 1 << (sum(gaps)//2)
        self.D = self.a*self.b-1
        self.first = self.solve((1, 1))
        self.pattern = tuple(int(x) for s in gaps for x in "0"*s+"1")

    def R(self, x):
        return (self.b*x[1], self.a*x[0])

    def Q(self, x):
        return sub(self.R(x), x)

    def solve(self, y):
        return scale(Fraction(1, self.D), add(y, self.R(y)))

    def form(self, sign, x):
        return self.a*x[0]+sign*self.q*x[1]

    def active(self, x):
        return tuple(part(abs(sign*self.q-1), self.form(sign, x).denominator)
                     for sign in SIGNS)

    def real(self, x):
        origin = self.solve(scale(-1, self.R(x)))
        for j in range(self.D):
            y = ((origin[0]+Fraction(j, self.D))%1,
                 (origin[1]+Fraction(j*self.a, self.D))%1)
            r = add(self.Q(y), self.R(x))
            check(all(0 < v < 1 for v in y), "integral position")
            check(all(t.denominator == 1 for t in r), "symbol")
            check(0 <= r[0] < 2*self.b and 0 <= r[1] < 2*self.a, "symbol range")
            yield y, tuple(map(int, r))

    def direct(self, x):
        """Solve each candidate separately without using grid spacing."""
        out = set()
        for r in product(range(2*self.b), range(2*self.a)):
            y = self.solve(sub(r, self.R(x)))
            if min(y) > 0 and max(y) < 1:
                out.add((y, r))
        return out

    def packed(self, word):
        """Convert a literal cut to the two receiving coordinates."""
        U, t, H, C = [], [], [], []
        i = 0
        for gap in self.gaps:
            low = high = 0
            for v, h in word[i:i+gap]:
                low, high = 2*low+v, 2*high+h
            c, Z = word[i+gap]
            U.append(Z+c)
            t.append(low)
            H.append(high)
            C.append(c)
            i += gap+1
        return tuple(tuple(reversed(seq)) for seq in (U, t, H, C))

    def literal(self, n, levels):
        """Check projected symbols against actual successive columns."""
        rows = [(x, self.first) for x in columns(n+1, self.pattern, ())]
        check(rows, "empty first layer")
        count = changes = 0
        for _ in range(levels):
            new = []
            for word, x in rows:
                U, t, H, _ = self.packed(word)
                observed = set()
                for target in columns(n+1, self.pattern, word):
                    V, s, h, C = self.packed(target)
                    r = add(scale(2, H), C)
                    y = self.solve(sub(r, self.R(x)))
                    check(s == H, "carry agreement")
                    check(add(self.Q(V), h) == sub(add(scale(n, r), scale(2, H)),
                                                  add(self.R(U), t)), "transport")
                    check(all(0 < v < 1 for v in y), "accepted symbol")
                    observed.add((y, r))
                    changes += self.active(x) != self.active(y)
                    new.append((target, y))
                expected = {(y, r) for y, r in self.real(x) if tuple(j//2 for j in r) == H}
                check(observed == expected, ("literal successor", self.gaps, x, word))
                count += 1
            rows = new
        return count, changes


def active_paths(pair, depth, prefix=None):
    """Grow every retained path, solving its parameter digit at each step."""
    start = prefix or pair.first
    factors = pair.active(start)
    d = factors[0]*factors[1]
    den = lcm(*(a.denominator for a in start))
    if den%d:
        # Wait one step to expose the full exponent of every active prime.
        start = next(y for y, _ in pair.real(start) if pair.active(y) == factors)
        den = lcm(*(a.denominator for a in start))
    check(d > 1 and den%d == 0, "unsaturated projected slope")
    m = den//d
    nodes = [(start, (0, 0), (0, 0), 0)]
    hist = []
    transitions = 0
    for i in range(depth):
        new = []
        for x, A, t, k in nodes:
            step = m*d**i
            slope = scale(step, pair.Q(x))
            congruences = {}
            children = 0
            for sign, mod in zip(SIGNS, factors):
                u = pair.form(sign, slope)
                check(u.denominator == 1 and gcd(u.numerator, mod) == 1, "unit slope")
            for y, r in pair.real(x):
                nxt = pair.active(y)
                check(all(b%a == 0 for a, b in zip(factors, nxt)), "lost prime")
                transitions += 1
                if nxt != factors:
                    continue
                check(y[0].denominator == y[1].denominator == step*d*d, "growth")
                children += 1
                if pair.gaps == (3, 1) and factors == (1, 5):
                    check(not (5*y[0]+4*x[0])%1 and not (2*y[0]+y[1])%1, "circle")
                if pair.a == pair.b and factors[1] == 1:
                    check(y[0] == y[1] and r[0] == r[1], "equal-gap reduction")
                H = tuple(v//2 for v in r)
                if H not in congruences:
                    z = []
                    for digit in range(d):
                        delta = sub(add(A, scale(digit, slope)), H)
                        if all(not residue(pair.form(sign, delta), mod)
                               for sign, mod in zip(SIGNS, factors)):
                            z.append(digit)
                    check(len(z) == 1, "unique digit")
                    congruences[H] = z[0]
                digit = congruences[H]
                v = k+digit*d**i
                U = pair.solve(sub(add(A, scale(digit, slope)), H))
                B = sub(add(scale(m*v, r), scale(2, H)), add(pair.R(U), t))
                check(all(gcd(val.denominator, d) == 1 for val in B), "inactive denominators")
                new.append((y, B, H, v))
            check(children == d, "real branching")
        check(len(new) == d**(i+1), "mean")
        for c in range(2):
            check(len({y[c] for y, *_ in new}) == len(new), "coordinate injection")
        freq = Counter(v for *_, v in new)
        hist.append(dict(nonempty=len(freq), peak=max(freq.values()), paths=len(new)))
        nodes = new
    return dict(gaps=pair.gaps, active=factors, depth=depth, transitions=transitions, levels=hist)


def circle_faces():
    """Take one isolated crossing of the second coordinate at each depth."""
    p = Pair((3, 1))
    rows = []
    for h in range(1, 6):
        v = Fraction(2*4**h//3 | 1, 2*4**h)
        check(((-4)**h*v)%1 == Fraction(1, 2), "crossing")
        check(all((2*(-4)**i*v)%1 for i in range(h)), "earlier face")
        offset = Fraction(1, 4*4**h)
        words = []
        for t in (v-offset, v+offset):
            paths = {(): t}
            for _ in range(h):
                nxt = {}
                for word, u in paths.items():
                    x = (u, (-2*u)%1)
                    for j in range(5):
                        w = ((j-4*u)/5)%1
                        y = (w, (-2*w)%1)
                        r = add(p.Q(y), p.R(x))
                        check(all(z.denominator == 1 for z in r), "circle symbol")
                        nxt[word+(tuple(map(int, r)),)] = w
                paths = nxt
            words.append(set(paths))
        x, = words[0]-words[1]
        y, = words[1]-words[0]
        delta = tuple(a//2-b//2 for a, b in zip(x[-1], y[-1]))
        check(x[:-1] == y[:-1] and p.form(-1, delta)%5, "final digit changed")
        rows.append(dict(depth=h, paths=len(words[0]), symbols=[x[-1], y[-1]]))
    return rows


def verify():
    rows, raw = [], []
    for gaps, depth in [((2, 2), 4), ((3, 1), 4), ((1, 3), 3), ((4, 2), 1),
                        ((3, 3), 2), ((5, 3), 1), ((6, 2), 1), ((7, 3), 1)]:
        p = Pair(gaps)
        check(set(p.real(p.first)) == p.direct(p.first), "quotient grid")
        rows.append(active_paths(p, depth))
        extra = next((y for y, _ in p.real(p.first) if p.active(y) != p.active(p.first)), None)
        if extra:
            rows.append(active_paths(p, 1, extra))
        if sum(gaps) <= 6:
            size = (p.D+1)**6
            cases = 15 if p.D == 15 else 4
            counts = [p.literal(size+i, 3 if p.D == 15 else 2) for i in range(cases)]
            raw.append(dict(gaps=gaps, bases=cases, checks=sum(t for t, _ in counts),
                            activating_edges=sum(e for _, e in counts)))
    return dict(projections=rows, literal=raw, circle=circle_faces(),
                transitions=sum(r["transitions"] for r in rows),
                raw_checks=sum(r["checks"] for r in raw))


if __name__ == "__main__":
    data = verify()
    REPORT.write_text(json.dumps(data, indent=2)+"\n")
    print(data["transitions"], "projected edges,", data["raw_checks"], "raw cut checks")
