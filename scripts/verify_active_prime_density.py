#!/usr/bin/env python3
"""Independent exact grid and crossing controls for the gap-independent density proof."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import gcd, lcm
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.inward_sieve import add, scale, sub
from scripts.verify_multiple_overflow_density import check, columns
from scripts.verify_two_overflow_density import part, residue

REPORT = ROOT / "results/active_prime_density.json"


def order(x):
    return lcm(*(a.denominator for a in x))


def fractional(x):
    return tuple(t%1 for t in x)


class Grid:
    """Use scalar cyclic substitution, including the non-generating initial vectors."""

    def __init__(self, gaps):
        self.gaps = tuple(gaps)
        self.g = len(gaps)
        if self.g < 2 or min(gaps) < 1 or sum(gaps) <= self.g:
            raise ValueError("need positive gaps with more ordinary rows than overflows")
        self.l = tuple(1 << s for s in gaps)
        self.D = (1 << sum(gaps))-1
        if gcd(self.g, self.D) > 1:
            raise ValueError("non-cyclic tower outside theorem")
        self.first = self.solve((1,)*self.g)
        check(all(0 < a < 1 for a in self.first), "interior first point")
        self.step = [1]
        for length in self.l[:-1]:
            self.step.append(self.step[-1]*length)
        self.d = self.active(self.first)

    def R(self, x):
        a = tuple(u*v for u, v in zip(self.l, x, strict=True))
        return a[-1:]+a[:-1]

    def Q(self, x):
        return sub(self.R(x), x)

    def solve(self, a):
        """Solve l_i x_i = a_(i+1)+x_(i+1) by closing the first coordinate."""
        z = 0
        for length, value in zip(self.l, a[1:]+a[:1], strict=True):
            z = z*length+value
        x = [Fraction(z, self.D)]
        for length, value in zip(self.l[:-1], a[1:], strict=True):
            x.append(x[-1]*length-value)
        return tuple(x)

    def project(self, v, d):
        """Q-divisibility at the active primes on possibly rational input."""
        return residue(self.solve(v)[0]*self.D, d)

    def active(self, x):
        return part(self.D, order(x))

    def real(self, x):
        """Return every real successor, its symbol and its full prime support."""
        den = order(x)
        modulus = self.D*den
        old = tuple(int(t*modulus) for t in self.R(x))
        origin = self.solve(scale(-1, old))
        check(order(origin) == 1, "shift")
        values = [int(i) for i in origin]
        delta = scale(den, self.step)
        classes = set()
        for _ in range(self.D):
            nums = tuple(t%modulus for t in values)
            check(min(nums) > 0 and nums[0] not in classes, "coordinate projection")
            classes.add(nums[0])
            r = add(self.Q(nums), old)
            check(all(v%modulus == 0 for v in r), "non-integral symbol")
            word = tuple(v//modulus for v in r)
            check(all(0 <= w < 2*l for w, l in zip(word, self.l[-1:]+self.l[:-1])), "symbol range")
            y = tuple(Fraction(a, modulus) for a in nums)
            t = order(y)
            check(all(a.denominator == t for a in y), "common reduced denominator")
            check(t//gcd(t, self.D) == den, "prime exponents")
            yield y, word, part(self.D, t)
            values = add(values, delta)

    def literal(self, n):
        """Compare every chronological column move at the first two layers."""
        pattern = tuple(i for gap in self.gaps for i in [0]*gap+[1])
        raw = columns(n+1, pattern, ())
        grid = [(r, a) for _, r, a in self.real(self.first)]
        total = accepted = 0
        for cut in raw:
            high = []
            index = 0
            for gap in self.gaps:
                packed = 0
                for low, h in cut[index:index+gap]:
                    check(low == 0, "ordinary low")
                    packed = packed*2+h
                high.append(packed)
                index += gap+1
            h = tuple(high[-1:]+high[:-1])
            expected = {r for r, _ in grid if tuple(i//2 for i in r) == h}
            seen = set()
            for candidate in columns(n+1, pattern, cut):
                bits = tuple(c for bit, (c, _) in zip(pattern, candidate) if bit)
                seen.add(add(scale(2, h), bits[-1:]+bits[:-1]))
                total += 1
            check(seen == expected, "live edges from explicit split")
            accepted += len(seen)
        return len(raw), total, accepted


def tower(gaps, depth, activates=False):
    s = Grid(gaps)
    x = s.first
    if activates:
        x = next(y for y, _, b in s.real(x) if b != s.d)
    d = s.active(x)
    if order(x)%d:
        x = next(y for y, _, b in s.real(x) if b == d)
    check(order(x)%d == 0, "unsaturated first point")
    m = order(x)//d
    zero = (0,)*s.g
    nodes = [(x, zero, zero, 0)]
    counters = []
    for i in range(depth):
        nxt = []
        frequencies = Counter()
        step = m*d**i
        for v, A, t, k in nodes:
            slope = scale(step, s.Q(v))
            unit = s.project(slope, d)
            check(order(slope) == gcd(unit, d) == 1, "active slope")
            inv = pow(unit, -1, d)
            count = 0
            for y, r, z in s.real(v):
                frequencies[z] += 1
                check(z%d == 0, "deactivation")
                if z != d:
                    continue
                count += 1
                h = tuple(a//2 for a in r)
                digit = s.project(sub(h, A), d)*inv%d
                U = s.solve(sub(add(A, scale(digit, slope)), h))
                check(gcd(d, order(U)) == 1, "failed active congruence")
                parameter = k+step*digit
                B = sub(add(scale(parameter, r), scale(2, h)), add(s.R(U), t))
                nxt.append((y, B, h, parameter))
            check(count == d, "retained branching")
        nodes = nxt
        check(len(nodes) == d**(i+1), "population mean")
        for c in range(s.g):
            check(len({v[c] for v, *_ in nodes}) == len(nodes), "non-injective projection")
        freq = Counter(k for *_, k in nodes)
        counters.append(dict(edges=sum(frequencies.values()), supports=dict(sorted(frequencies.items())),
                             retained=len(nodes), parameters=len(freq), peak=max(freq.values())))
    return dict(gaps=gaps, determinant=s.D, initial=s.d, active=d, depth=depth, levels=counters)


def crossing(gaps, x, y, direction, wrapped):
    """Cross a specified face on an actual rational subspace in one step.

    The parent and child lifts x,y satisfy Q y + R x integral.
    Displace the child along the line and solve for the parent.
    The two inputs differ only along this line of the subspace.
    """
    s = Grid(gaps)
    origins = []
    for sign in (-1, 1):
        delta = scale(Fraction(sign, 1000003), direction)
        # Invert R for the parent displacement, keeping Q y + R x fixed.
        q = s.Q(delta)
        a = tuple(-q[(i+1)%s.g]/s.l[i] for i in range(s.g))
        u, v = fractional(add(x, a)), fractional(add(y, delta))
        r = add(s.Q(v), s.R(u))
        check(all(t > 0 for t in u+v) and order(r) == 1, "face inputs")
        origins.append((u, v, tuple(map(int, r))))
    old, new = origins
    check(all(abs(a-b) < Fraction(1, 10) for a, b in zip(old[0], new[0])), "earlier crossing")
    jumps = [i for i, v in enumerate(sub(old[1], new[1])) if abs(v) > Fraction(1, 2)]
    check(jumps == wrapped, "wrap positions")
    h = [tuple(t//2 for t in r) for _, _, r in origins]
    delta = s.project(sub(h[1], h[0]), s.d)
    check(delta != 0, "required digit did not change")
    return dict(gaps=gaps, support=s.d, symbols=[a[-1] for a in origins],
                simultaneous=jumps, projected_change=delta)


def face_controls():
    rows = []
    # A repeated two-dimensional schedule. Both copies wrap at once.
    for gaps in ((1, 2)*2, (1, 2)*4):
        w = len(gaps)//2
        rows.append(crossing(gaps, (Fraction(1, 4), Fraction(1, 4))*w,
                             (0, Fraction(1, 2))*w, (1, 0)*w, list(range(0, 2*w, 2))))
    # A one-dimensional orbit with alternating signs and magnitudes.
    for w in (2, 4):
        direction = (1, -2)*w
        rows.append(crossing((3, 1)*w, scale(Fraction(1, 8), direction),
                             scale(Fraction(1, 2), direction), direction, list(range(1, 2*w, 2))))
    # A proper plane for (5,1,1,1), selected by 17 from D=255.
    # Its defining equation is R^2 v=-16v.
    gaps = (5, 1, 1, 1)
    u, v = (1, 0, -4, 0), (0, 4, 0, -1)
    s = Grid(gaps)
    for vec in (u, v):
        check(s.R(s.R(vec)) == scale(-16, vec), "selected plane")
    # With child y, R x = -Q y modulo integers. Add R^-1 u to the parent.
    y = add(scale(Fraction(1, 4), u), scale(Fraction(1, 9), v))
    z = sub(u, s.Q(y))
    x = tuple(z[(i+1)%4]/s.l[i] for i in range(4))
    rows.append(crossing(gaps, x, y, u, [2]))
    return rows


def schedule_table(limit):
    """Classify positive cyclic gap compositions by the two gcd tests."""
    rows = []
    for p in range(5, limit+1):
        for g in range(2, (p-1)//2+1):
            m = p-g
            D = 2**m-1
            old = extended = excluded = 0
            for gaps in combinations(range(1, m), g-1):
                bits = (0,)+gaps+(m,)
                a = tuple(b-c for b, c in zip(bits[1:], bits))
                if any(a > a[j:]+a[:j] for j in range(1, g)):
                    continue
                if gcd(g, D) > 1:
                    excluded += 1
                    continue
                w = 1+sum(1 << v for v in gaps)
                if gcd(D, w) == 1:
                    old += 1
                else:
                    extended += 1
                s = Grid(a[::-1])
                check(s.first[0]*D == w, "bit expansion")
                den = order(s.first)
                q = 2**(m//g)
                if not m%g:
                    if (q-1)%den == 0:
                        check(len(set(a)) == 1, "positive line")
                    if not g%2 and (q+1)%den == 0:
                        check(q == 4 and sorted(a[:2]) == [1, 3] and a == a[:2]*(g//2),
                              "negative line")
            rows.append(dict(period=p, growth=g, cyclic=old, extended=extended,
                             outside_gcd=excluded))
    return rows


def verify():
    records = [tower(s, k, activation) for s, k, activation in [
        ((2, 1, 2, 1), 3, False), ((2, 1, 2, 1), 1, True),
        ((3, 1, 3, 1), 3, False), ((5, 1, 1, 1), 2, False),
        ((7, 1, 1), 1, False), ((3, 3, 3), 2, False),
        ((1, 2, 3, 3), 1, False), ((2, 5, 4), 1, False),
        ((2, 4, 2, 1, 1), 1, False), ((1, 2, 1, 1, 4), 1, False)]]
    controls = []
    for gaps in ((2, 1)*2, (3, 1)*2, (7, 1, 1), (5, 1, 1, 1), (1, 2, 3, 3)):
        s = Grid(gaps)
        for k in (0, 1, 6):
            n = s.D**5+k
            first, edges, symbols = s.literal(n)
            controls.append(dict(gaps=gaps, n=n, exterior=first, edges=edges, symbols=symbols))
    return dict(schedules=schedule_table(18), grids=records, literal=controls,
                faces=face_controls(), edges=sum(v["edges"] for r in records for v in r["levels"]))


if __name__ == "__main__":
    report = verify()
    REPORT.write_text(json.dumps(report, indent=2)+"\n")
    print(report["edges"], "real edges,", sum(r["extended"] for r in report["schedules"]),
          "additional schedules,", len(report["faces"]), "crossings")
