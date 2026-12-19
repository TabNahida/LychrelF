#!/usr/bin/env python3
"""Finite tests of the two independent sieves for one growing digit per period."""
from collections import Counter
from itertools import product
import json
from math import gcd
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.verify_one_overflow_density import bits, fraction

REPORT = ROOT / "results/two_sided_density.json"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def literal(n, L, outer):
    """Enumerate all carries, including unequal outputs and zero ordinary bits.

    Close a linear equation for the first sum. Verify the resulting low
    and high digits separately at each step. Return (U,t,h,C) tuples.
    """
    b = n+1
    before, low, high, c = outer or (0, 0, 0, 0)
    groups = [bits(x, L.bit_length()-1) for x in range(L)]
    out = []
    for f, C, t, h in product(range(int(not outer), 2), range(2), range(L), range(L)):
        lead = before-c+f
        if not int(not outer) <= lead < b:
            continue
        offsets = list(zip(groups[low], groups[high], groups[t], groups[h]))
        q = 0
        for a, z, A, H in offsets:
            q = (q+a-b*A)+(q+H-b*z)
        q0, rem = divmod(-(q+c-b*C+lead), L-1)
        if rem or not 0 <= q0 <= 2*n:
            continue
        q = q0
        for a, z, A, H in offsets:
            x, y = q+a-b*A, q+H-b*z
            if not (0 <= x <= n and int(not outer) <= y <= n):
                break
            q = x+y
        else:
            x = q+c-b*C
            Z = q-b*f
            if 0 <= x <= n and -1 <= Z <= n and x+lead == q0:
                out.append((Z+C, t, h, C))
    return sorted(out)


def inward_layer(L, n, a, den, key, t):
    """Use a real fraction a/den and the unsplit integer key A."""
    D = L-1
    first = (L*a)//den+1
    for r in range(first, first+D):
        h = r//2
        U, rem = divmod(key-h, D)
        if not rem:
            yield r*den-L*a, n*r-L*U+2*h-t, h, r%2


def split(D, key, t, C):
    """Keep *both* high integers at a tie."""
    U, h = divmod(key, D)
    yield U, t, h, C
    if h == 0:
        yield U-1, t, D, C


def inward(p, n, depth, compare=False):
    L = 1 << (p-1)
    D = L-1
    nodes = [(1, n, 0, 1)]
    den = D
    series = [1]
    checks = ties = 0
    if compare:
        check(literal(n, L, None) == sorted(split(D, n, 0, 1)), "outermost layer")
        checks += 1
    for _ in range(depth):
        following = []
        for a, key, t, C in nodes:
            rows = list(inward_layer(L, n, a, den, key, t))
            if compare:
                raw = []
                for state in split(D, key, t, C):
                    raw.extend(literal(n, L, state))
                    checks += 1
                ties += int(key%D == 0)
                predicted = [out for _, v, h, c in rows for out in split(D, v, h, c)]
                check(sorted(raw) == sorted(predicted), "inward successors")
                for z, v, h, c in rows:
                    check(0 < z < D*den and gcd(z, D) == 1, "inward denominator")
                    for U, *_ in split(D, v, h, c):
                        check(abs(U*D*den-n*z) < 3*L**(len(series)+2), "inward error")
            following.extend(rows)
        nodes = following
        series.append(len(nodes))
        den *= D
    return series, checks, ties


def outward(p, J, n, depth):
    """Independently evaluate the other necessary condition, keeping multiplicity."""
    a, m = fraction(p, J)
    check(n%m == 0, "fraction")
    L = 1 << (p-1)
    D = L-1
    r = J ^ 1
    start = m*r-D*a
    if not 0 < start < m*L:
        return 0
    den = m*L
    nodes = [(start, n*r-D*(n//m)*a+J//2, J//2)]
    for _ in range(depth):
        following = []
        for x, key, h in nodes:
            U, t = divmod(key, L)
            for r in (2*t, 2*t+1):
                y = den*r-D*x
                if 0 < y < L*den:
                    following.append((y, n*r-D*U+2*t-h, t))
        den *= L
        nodes = following
    return len(nodes)


def control(p, depth):
    L = 1 << (p-1)
    D = L-1
    values = []
    cases = ties = 0
    base = (12*L**(depth+3)//D**depth+1)*D**depth
    for residue in range(D**depth):
        row, count, equal = inward(p, base+residue, depth, True)
        check(row == inward(p, residue, depth)[0], "residue sufficiency")
        cases += count
        ties += equal
        values.append(row)
    for i in range(depth):
        for r in range(D**i):
            s = [values[j][i+1] for j in range(r, D**depth, D**i)]
            check(sum(s) == len(s)*values[r][i], "prefix mean")
    return dict(period=p, depth=depth, residues=len(values), literal_comparisons=cases,
                ties=ties, population=dict(sorted(Counter(row[-1] for row in values).items())))


def local_grid(L, n, depth):
    D = L-1
    maxima = []
    for i in range(1, depth+1):
        modulus = D**i
        den = 3*L**i
        peak = 0

        def explore(a, A, t):
            states = [(a, A, t, 0)]
            current = den
            for _ in range(i):
                states = [v for x, key, old, _ in states
                          for v in inward_layer(L, n, x, current, key, old)]
                current *= D
            return sorted(x for x, *_ in states)

        for a in range(1, den, 3):
            points = []
            for A in range(modulus):
                ys = explore(a, A, 0)
                shift = D*pow(L, -1, modulus)
                check(explore(a, (A-shift)%modulus, 1) == ys, "compensation")
                peak = max(peak, len(ys))
                points.extend(ys)
            start = ((-L)**i*a)%den
            check(sorted(points) == [start+j*den for j in range(modulus)], "inward grid")
        maxima.append(peak)
    check(maxima == sorted(maxima) and maxima[0] == 2, "inward maxima")
    if depth >= 3:
        check(maxima[2] > maxima[0], "growth of maxima")
    return dict(L=L, n=n, maxima=maxima)


def joint(p, J, depth):
    """Test both conditions directly on one complete block of k with n=m^2 k."""
    L = 1 << (p-1)
    D = L-1
    _, m = fraction(p, J)
    total = (L*D)**depth
    start = (12*L**(depth+3)//total+1)*total
    pairs = Counter()
    for k in range(start, start+total):
        n = m*m*k
        x = inward(p, n, depth)[0][-1]
        y = outward(p, J, n, depth)
        pairs[x, y] += 1
    first = Counter(inward(p, n, depth)[0][-1] for n in range(D**depth))
    last = Counter(outward(p, J, m*k, depth) for k in range(L**depth))
    check(pairs == Counter({(a, b): s*t for a, s in first.items() for b, t in last.items()}),
          "joint distribution")
    return dict(period=p, J=J, depth=depth, size=total,
                inward=sum(s for (a, b), s in pairs.items() if a),
                outward=sum(s for (a, b), s in pairs.items() if b),
                both=sum(s for (a, b), s in pairs.items() if a and b))


def verify():
    rows = [control(p, depth) for p, depth in ((3, 6), (4, 3), (5, 2), (6, 1))]
    grids = [local_grid(4, n, 3) for n in range(9)]+[local_grid(8, n, 2) for n in range(7)]
    combined = [joint(p, J, depth) for p, depth in ((3, 3), (4, 2), (5, 1))
                for J in range(1, 2**p-1)]
    return dict(layers=sum(r["literal_comparisons"] for r in rows),
                ties=sum(r["ties"] for r in rows), parameters=sum(r["size"] for r in combined),
                inward=rows, grid=grids, combined=combined)


if __name__ == "__main__":
    result = verify()
    REPORT.write_text(json.dumps(result, indent=2)+"\n")
    print({k: result[k] for k in ("layers", "ties", "parameters")})
