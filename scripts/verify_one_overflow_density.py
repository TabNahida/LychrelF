#!/usr/bin/env python3
"""Finite arithmetic checks for docs/one-overflow-density.md."""
from collections import Counter
from itertools import product
import json
from math import gcd
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "results/one_overflow_density.json"


def check(condition, why):
    if not condition:
        raise ValueError(why)


def bits(value, width):
    return [(value >> i) & 1 for i in reversed(range(width))]


def pack(seq):
    a = 0
    for x in seq:
        a = 2*a+x
    return a


def actual(b, p, U, t, h, C):
    """Invert the ordinary columns without equating any carries in advance."""
    inner = list(zip(bits(t, p-1), bits(h, p-1)))
    rows = []
    for high_out in (0, 1):
        z = U-C
        q = z+b*high_out
        if not 0 <= q <= 2*b-2:
            continue
        stack = [(q, [], [])]
        for low, high in reversed(inner):
            new = []
            for result, lows, highs in stack:
                for c, a in product((0, 1), repeat=2):
                    s, odd = divmod(result-c-high+b*(low+a), 2)
                    if odd or not (0 <= s <= 2*b-2):
                        continue
                    x = s+c-b*low
                    y = s+high-b*a
                    if 0 <= x < b and 0 <= y < b:
                        new.append((s, [c]+lows, [a]+highs))
            stack = new
        for total, lows, highs in stack:
            for c in (0, 1):
                x = q+c-b*C
                y = total-x
                if 0 <= x < b and 0 <= y < b:
                    rows.append((y-high_out+c, pack(lows), pack(highs), c))
    return sorted(rows)


def fraction(p, J):
    B = 2**p-1
    g = gcd(J, B)
    return J//g, B//g


def check_residues(p, J, N):
    """Count every parameter residue and compare all layers with literal carries."""
    L = 1 << (p-1)
    D = L-1
    a, m = fraction(p, J)
    checked = 0
    populations = []
    flips = J ^ 1
    for residue in range(L**N):
        k = (2*D+2)*L**(N+1)+residue
        n = m*k
        U = a*k
        t = J//2
        # Check both predecessors of the unchanged stable cut.
        expected = [(U, t, t, c) for c in (0, 1)]
        check(actual(n+1, p, U, t, t, J%2) == expected, "stable cut")
        # State includes numerator and denominator of the successive real fraction.
        stack = [(U, t, t, flips%2, a, m)]
        for i in range(N+1):
            new = []
            for U, t, h, C, num, den in stack:
                checked += 1
                r = 2*t+C
                V, T = divmod(n*r-D*U+2*t-h, L)
                v, d = r*den-D*num, den*L
                check(abs(V*d-n*v) <= 2*D*d and v%2 == 1, "error or slope")
                check(gcd(v, m) == 1 and (D*v)%d, "odd factor")
                expected = []
                if 0 < v < d:
                    for c in (0, 1):
                        expected.append((V, T, t, c))
                        new.append((V, T, t, c, v, d))
                check(actual(n+1, p, U, t, h, C) == expected, "literal columns")
            stack = new
        populations.append(len(stack)//2)
    survives = 0 < flips*m-D*a < L*m
    check(sum(populations) == (L**N if survives else 0), "mean")
    # Residues are listed in increasing order, with the first digit least significant.
    for i in range(N, 0, -1):
        groups = [sum(populations[x::L**(i-1)]) for x in range(L**(i-1))]
        check(all(s%L == 0 for s in groups), "prefix mean")
        if i == N:
            hist = Counter(populations)
        populations = [s//L for s in groups]
    return dict(period=p, J=J, depth=N, residues=L**N, columns_checked=checked,
                populations=dict(sorted(hist.items())))


def local(L, n, u, den, A, h, depth):
    """All descendants from one initial parameter residue in the local model."""
    D = L-1
    nodes = [(u, A, h)]
    for _ in range(depth):
        new = []
        for x, key, old in nodes:
            V, t = divmod(key, L)
            for r in (2*t, 2*t+1):
                y = r*den-D*x
                if 0 < y < den*L:
                    new.append((y, n*r-D*V+2*t-old, t))
        nodes = new
        den *= L
    return sorted(x for x, _, _ in nodes)


def grid(L, n, depth):
    """Test all real intervals, local residues, and level-by-level maxima."""
    D = L-1
    peaks = []
    for j in range(1, depth+1):
        peak = 0
        den = 2*D**j
        mod = L**j
        for u in range(1, den, 2):
            ys = []
            for key in range(mod):
                output = local(L, n, u, den, key, 0, j)
                peak = max(peak, len(output))
                ys.extend(output)
                # With h=D, changing A by -L compensates the change of h.
                check(local(L, n, u, den, (key-L)%mod, D, j) == output, "high shift")
            start = ((-D)**j*u)%den
            check(sorted(ys) == [start+i*den for i in range(mod)], "real grid")
        peaks.append(peak)
    check(peaks == sorted(peaks) and peaks[0] == 2, "monotone peak")
    return dict(L=L, n=n, maxima=peaks)


def verify():
    rows = []
    for p, N in ((3, 5), (4, 3), (5, 2), (6, 2), (7, 1)):
        for J in range(1, 2**p-1):
            rows.append(check_residues(p, J, N))
    maxima = [grid(4, n, 4) for n in range(16)]
    maxima.extend(grid(8, n, 2) for n in range(8))
    return dict(rows=rows, local_checks=maxima, total_residues=sum(r["residues"] for r in rows),
                layers=sum(r["columns_checked"] for r in rows))


if __name__ == "__main__":
    report = verify()
    REPORT.write_text(json.dumps(report, indent=2)+"\n")
    print(report["total_residues"], "residues,", report["layers"], "literal layers")
