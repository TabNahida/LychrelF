#!/usr/bin/env python3
"""Exact weighted closed walks inside two ordinary reverse-and-add families."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# initial phase, number of maps to phase zero, output pair sums, N, scaled rate
CASES = {13: (6, 4, (13, 16), 150, 27867), 197: (3, 3, (56, 154), 32, 429864)}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def reference(b):
    if b == 13:
        data = json.loads((ROOT / "results/base13_one_run.json").read_text())
        return [int(x, 13) for x in data["seeds"]["AX"]], 8
    data = json.loads((ROOT / "results/base197_one_run_audit.json").read_text())
    return next(row["digits"] for row in data["seeds"] if row["bulk"] == 28), 28


def step(b, digits):
    output, carry = [], 0
    for a, d in zip(digits, reversed(digits)):
        carry, x = divmod(a+d+carry, b)
        output.append(x)
    if carry:
        output.append(carry)
    return output[::-1]


def trajectory(b, k):
    seed, d = reference(b)
    w = len(seed)//2
    x = seed[:w] + [d]*k + seed[w:]
    terms = []
    for _ in range(10 if b == 13 else 6):
        terms.append(x)
        x = step(b, x)
    check(x == seed[:w]+[d]*(k+3)+seed[w:], "reference")
    return terms


def start_cut(b):
    first, steps, _, _, _ = CASES[b]
    _, d = reference(b)
    word = "0010000101" if b == 13 else "010101"
    cut = []
    for i, overflow in enumerate(word):
        c = int(2*d >= b)
        d = 2*d % (b-1)
        if i >= first:
            cut.append((c, c, d if overflow == "1" else -1))
    check(len(cut) == steps, "cut length")
    return tuple(cut)


def transitions(b, state, targets):
    """Label edges by the input pair sum. Each split contributes once."""
    choices = [(r, (), r) for r in range(2*b-1)]
    for c, h, pending in state:
        new = []
        for r, path, original in choices:
            C, x = divmod(r+c, b)
            for H in (0, 1):
                y = r+H-b*h
                if 0 <= y < b:
                    out = x+(pending if pending >= 0 else y)
                    layer = (C, H, y if pending >= 0 else -1)
                    new.append((out, path+(layer,), original))
        choices = new
    for r, path, original in choices:
        if r in targets:
            yield path, original


def inverse_transitions(b, state, targets):
    """Start at each target and solve each pair equation in reverse order."""
    work = [(t, ()) for t in targets]
    for c, h, pending in reversed(state):
        prev = []
        for t, path in work:
            for C, H in product((0, 1), repeat=2):
                if pending < 0:
                    twice = t + b*(C+h) - c - H
                    if twice % 2:
                        continue
                    r = twice//2
                else:
                    r = t + b*C - pending - c
                x, y = r+c-b*C, r+H-b*h
                if 0 <= r <= 2*b-2 and 0 <= x < b and 0 <= y < b:
                    layer = (C, H, -1 if pending < 0 else y)
                    prev.append((r, (layer,)+path))
        work = prev
    for r, path in work:
        yield path, r


def matrix(b):
    targets = CASES[b][2]
    nodes = [start_cut(b)]
    ids = {nodes[0]: 0}
    rows = []
    for cut in nodes:
        row = Counter()
        edges = list(transitions(b, cut, targets))
        check(Counter(edges) == Counter(inverse_transitions(b, cut, targets)),
              "forward and inverse transfer disagree")
        for dest, r in edges:
            if dest not in ids:
                ids[dest] = len(nodes)
                nodes.append(dest)
            row[ids[dest]] += min(r+1, 2*b-1-r)
        rows.append(row)
    return rows


def multiply(rows, x):
    return [sum(weight*x[v] for v, weight in row.items()) for row in rows]


def controls(b, counts):
    """Count all literal choices of up to two pair sums by integer columns."""
    first, _, targets, _, _ = CASES[b]
    w = len(reference(b)[0])//2
    replayed = 0
    # An allowed sum in the phase-zero middle merges after a short prefix.
    for k in range(2, 19):
        terms = trajectory(b, k)
        for variation in product(targets, repeat=k//2):
            v = terms[0].copy()
            for j, r in enumerate(variation, w):
                v[j] = min(b-1, r)
                v[-1-j] = r-v[j]
            for i in range(4 if b == 13 else 3):
                check(v != v[::-1], "palindrome in merging prefix")
                v = step(b, v)
            check(v == terms[i+1], "failed to merge")
            replayed += 1
    # Check the complete closed walk language at widths one and two.
    # A sum sequence has at most one carry history on a closed block.
    start = start_cut(b)
    for m in (1, 2):
        paths = [(start, ())]
        for _ in range(m):
            paths = [(v, seq+(r,)) for u, seq in paths
                     for v, r in transitions(b, u, targets)]
        closed = [s for v, s in paths if v == start]
        check(len(closed) == len(set(closed)), "ambiguous carry history")
        total = 0
        for seq in closed:
            multiplicity = 1
            for r in seq:
                multiplicity *= len([a for a in range(b) if 0 <= r-a < b])
            total += multiplicity
            for k in (2*m+3, 2*m+4):
                terms = trajectory(b, k)
                v = terms[first].copy()
                for j, r in enumerate(seq, w+1):
                    v[j] = min(b-1, r)
                    v[-1-j] = r-v[j]
                for i in range(first, len(terms)):
                    check(v != v[::-1], "palindrome inside transfer")
                    v = step(b, v)
                for i in range(4 if b == 13 else 3):
                    check(v != v[::-1], "palindrome after transfer")
                    v = step(b, v)
                check(v == trajectory(b, k+3)[i+1], "closed path replay")
                replayed += 1
        check(total == counts[m], "weight mismatch")
    return replayed


def proof(b):
    first, steps, targets, power, rate = CASES[b]
    rows = matrix(b)
    x = [1]+[0]*(len(rows)-1)
    counts = [1]
    for _ in range(power):
        x = multiply(rows, x)
        counts.append(x[0])
    y = multiply(rows, x)
    check(x[0] > 0 and all(1000*a >= rate*c for a, c in zip(y, x)), "growth inequality")
    ratio = min(Fraction(a, c) for a, c in zip(y, x) if c)
    return dict(base=b, phase=first, transfers=steps, allowed=targets, vertices=len(rows),
                nonzero_entries=sum(map(len, rows)), power=power, positive=sum(v > 0 for v in x),
                rate=str(Fraction(rate, 1000)), minimum_ratio=str(ratio),
                counts_through_ten=counts[:11], closed_at_power=x[0],
                literal_checks=controls(b, counts))


if __name__ == "__main__":
    results = [proof(b) for b in CASES]
    (ROOT / "results/odd_one_run_counts.json").write_text(json.dumps(results, indent=2)+"\n")
    for row in results:
        print(row["base"], row["rate"], row["literal_checks"])
