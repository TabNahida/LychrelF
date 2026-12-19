#!/usr/bin/env python3
"""Uniform period-three counting inequalities and literal catalogue controls."""
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.one_run_catalog import catalogue, step
from scripts.verify_short_periods import check_seed

REPORT = ROOT / "results/one_run_multiplicity.json"
STATES = list(product((0, 1), repeat=4))
POWER = 32


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def coefficients(k, j, source, target, alternate, s):
    """Solve the two ordinary rows at b=49(k+4s)+1. Return the range slacks."""
    b = 49*(k+4*s)+1
    d = 4*j*(b-1)//7 % (b-1)
    total = 2*d
    if alternate:
        total += (b-1)*(1 if total < b-1 else -1)
    slacks = []
    for i in (2, 0):
        c, h = source[i:i+2]
        C, H = target[i:i+2]
        r, rem = divmod(total-c-H+b*(C+h), 2)
        if rem:
            return None
        x, y = r+c-b*C, r+H-b*h
        slacks.extend([r, 2*b-2-r, x, b-1-x, y, b-1-y])
        total = r
    return total, slacks


def edges(k, j):
    """Keep only choices with nonnegative affine slacks for every s>=0."""
    rows = [[] for _ in STATES]
    for u, source in enumerate(STATES):
        for v, target in enumerate(STATES):
            for flag in (False, True):
                a = coefficients(k, j, source, target, flag, 0)
                b = coefficients(k, j, source, target, flag, 1)
                # Both pair sums and the base have slopes divisible by four,
                # so the two parity tests are constant on the progression.
                check((a is None) == (b is None), "parity")
                if a is None:
                    continue
                r, slack = a
                t, other = b
                if any(x < 0 or y < x for x, y in zip(slack, other)):
                    continue
                base = 49*k+1
                intercept = min(r+1, 2*base-1-r)
                slope = min(t-r, 392-(t-r))
                check(slope >= 0, "split bound")
                rows[u].append((v, intercept, slope, r, t-r))
    return rows


def multiply(rows, x):
    y = [[0]*(1+len(x[0])) for _ in rows]
    for u, row in enumerate(rows):
        for v, a, d, _, _ in row:
            for i, z in enumerate(x[v]):
                y[u][i] += a*z
                y[u][i+1] += d*z
    return y


def matrix_proof(k, j):
    rows = edges(k, j)
    e, f = j//4, j//2%2
    root = STATES.index((e, e, f, f))
    v = [[int(i == root)] for i in range(len(rows))]
    for _ in range(POWER):
        v = multiply(rows, v)
    check(v[root][0] > 0, "closed path")
    y = multiply(rows, v)
    rate = 103 if k == 1 and j in (3, 4) else 123
    margins = []
    for a, x in zip(y, v):
        for z, low, high in zip(a, x+[0], [0]+x, strict=True):
            margins.append(100*z-rate*((49*k+1)*low+196*high))
    check(min(margins) >= 0, "polynomial inequality")
    return dict(residue=k, numerator=j, root=root, rate_percent=rate, power=POWER,
                comparisons=len(margins), minimum_margin=min(margins), rows=rows)


def split(b, r):
    x = min(r, b-1)
    return x, r-x


def merge(b, word, sums, start, steps):
    after = list(word)
    for i, r in enumerate(sums, start):
        after[i], after[-i-1] = split(b, r)
    after = tuple(after)
    for _ in range(steps):
        check(after != after[::-1], "palindromic intermediate")
        after = step(b, after)
        word = step(b, word)
    check(after == word, "failed to merge")


def controls(f, matrices):
    b, w = f.base, f.width
    digit = f.digit
    check_seed(b, tuple(map(int, f.schedule)), digit, list(f.seed))
    pattern = f.schedule
    tested = 0
    for i, bit in enumerate(pattern):
        if bit == "1":
            a = 2*digit
            t = a+(b-1)*(1 if a < b-1 else -1)
            check(sum(min(r+1, 2*b-1-r) for r in (a, t)) == b+1, "split count")
            for k in (4, 5):
                x = list(f.phases(k))[i]
                for pair in product((a, t), repeat=2):
                    merge(b, x, pair, w, 2)
                    tested += 1
        digit = 2*digit % (b-1)
    if pattern != "001":
        return tested
    k, rem = divmod(b-1, 49)
    j = f.digit // (7*k)
    check(not rem and j in (2, 3, 4, 5) and k%4 != 2, "period-three restriction")
    if k%4 == 0:
        d = 4*f.digit % (b-1)
        r = 2*f.digit
        t = r+((b-1)//4)*(1 if 2*d < b-1 else -1)
        count = sum(min(q+1, 2*b-1-q) for q in (r, t))
        check(28*(count-2) == (39 if j in (2, 5) else 41)*(b-1), "odd rate")
        for length in (4, 5):
            for pair in product((r, t), repeat=2):
                merge(b, f.word(length), pair, w, 4)
                tested += 1
    else:
        data = matrices[k%4, j]
        s, root = k//4, data["root"]
        paths = [(root, ())]
        for m in range(1, 6):
            paths = [(v, sums+(r+dr*s,)) for u, sums in paths
                     for v, a, t, r, dr in data["rows"][u]]
            closed = [sums for v, sums in paths if v == root]
            check(len(set(closed)) == len(closed), "duplicate input")
            for sums in closed:
                for length in (2*m+4, 2*m+5):
                    merge(b, f.word(length), sums, w+1, 4)
                    tested += 1
    return tested


def proof():
    matrices = {(k, j): matrix_proof(k, j) for k in (1, 3) for j in (2, 3, 4, 5)
                if k == 1 or j in (3, 4)}
    families = catalogue()
    literal = {str(b): controls(f, matrices) for b, f in families.items()}
    return dict(matrices=list(matrices.values()), literal_checks=literal,
                total_checks=sum(literal.values()))


if __name__ == "__main__":
    data = proof()
    REPORT.write_text(json.dumps(data, indent=2)+"\n")
    print(len(data["matrices"]), "uniform matrices,", data["total_checks"], "literal checks")
