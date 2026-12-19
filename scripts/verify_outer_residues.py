#!/usr/bin/env python3
"""Replay the two-layer obstructions and compare the full affine tables to raw digits."""
from collections import Counter
from itertools import product
import json
from math import gcd
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.adjacent_overflows import MINIMUM, describe, layers
from scripts.one_run_catalog import catalogue
from scripts.verify_multiple_overflow_density import columns, check
from scripts.verify_one_overflow_density import bits
from scripts.verify_two_sided_density import literal

REPORT = ROOT / "results/outer_residues.json"


def scalar():
    rows = []
    counts = Counter()
    for f in catalogue().values():
        if f.schedule.count("1") != 1:
            continue
        n, p = f.base-1, len(f.schedule)
        L = 1 << (p-1)
        full = n%(2*L-1) == 0
        r = n%(L-1)
        if full:
            check(1 <= r <= L//2, "full residue")
        if p == 3:
            counts[r] += 1
        rows.append([f.base, p, r, full])
    check(counts == {1: 74, 2: 74}, "period-three controls")
    # Check short unrestricted columns whenever B divides n. In the
    # excluded classes test only equal outgoing carries, as required by
    # the separate no-exception theorem on an accepting path.
    controls = 0
    for L in (4, 8, 16):
        D = L-1
        for k in range(1, D+1):
            n = (2*L-1)*k
            if 1 <= n%D <= L//2:
                continue
            for outer in literal(n, L, None):
                for U, t, h, C in literal(n, L, outer):
                    if t == outer[2]:
                        q = U+outer[0]
                        # For equal carries the overflow sum must be U+n*C.
                        if (0 <= U <= n and 0 <= U-C+outer[3] <= n and
                                L*q+outer[1]+h-2*(n+1)*t == U+n*C):
                            raise ValueError("unexpected equal-carry edge")
                controls += 1
    return dict(families=rows, full=sum(int(r[-1]) for r in rows),
                period_three=counts, layer_controls=controls)


def separate(gaps, n, z):
    pattern = tuple(int(x) for gap in gaps for x in "0"*gap+"1")
    outer = columns(n+1, pattern, ())
    successors = 0
    for word in outer:
        ordinary = [(a, h) for bit, (a, h) in zip(pattern, word) if not bit]
        check({a for a, h in ordinary} == {0}, "outer ordinary lows")
        check(len({h for a, h in ordinary}) == 1, "two high extremes")
        for cut in columns(n+1, pattern, word):
            successors += 1
            check(all(z[(i+1)%len(gaps)] <= 2**gap for i, gap in enumerate(gaps)),
                  "forbidden second layer")
            check(all(v == (1, n) for bit, v in zip(pattern, cut) if bit), "unequal outputs")
    return len(outer), successors


def gaps_check():
    rows = []
    for g in (2, 3, 4):
        for gaps in product(range(1, 5), repeat=g):
            if not g < sum(gaps) <= 7 or gaps > min(gaps[i:]+gaps[:i] for i in range(g)):
                continue
            D = 2**sum(gaps)-1
            # Solve z_next=l_i*z_i-n around the cycle by composing scalars.
            h = 0
            for gap in gaps:
                h = h*2**gap+1
            step = D//gcd(h, D)
            for n in sorted({step, 2*step, D, 2*D}):
                if n < 2:
                    continue
                z = [h*n//D]
                for gap in gaps:
                    z.append((z[-1] << gap)-n)
                check(z.pop() == z[0] and 0 < min(z) <= max(z) < n, "integral z")
                first, count = separate(gaps, n, z)
                if n%D == 0:
                    check(count == 0, "determinant obstruction")
                rows.append(dict(gaps=gaps, n=n, z=z, first=first, second=count))
    return rows


def specialize(state, m):
    a, h, pairs = state
    size = 1 << m
    low, high = int(a.at(size)), int(h.at(size))
    return tuple(zip(bits(low, m), bits(high, m)))+tuple((c, int(z.at(size))) for c, z in pairs)


def adjacent(t, sizes):
    symbolic = layers(t)
    records = []
    for m in sizes:
        if m <= 4-t:
            continue
        b = t*(2**m-1)+1
        pattern = (0,)*m+(1,)*(4-t)
        states = {()}
        counts = []
        while states:
            check(len(counts) < 10, "no raw exhaustion")
            states = {v for word in states for v in columns(b, pattern, word)}
            if 2**m >= MINIMUM:
                check(states == {specialize(s, m) for s in symbolic[len(counts)]},
                      ("specialized layer", m, t, len(counts)+1))
            counts.append(len(states))
        records.append(dict(ordinary=m, base=b, fronts=counts))
    return dict(multiplier=t, minimum=MINIMUM, fronts=list(map(len, symbolic)),
                levels=[[describe(s) for s in sorted(row)] for row in symbolic], direct=records)


def verify():
    cases = gaps_check()
    return dict(scalar=scalar(), separated=cases, unequal_examples=sum(bool(r["second"]) for r in cases),
                consecutive=[adjacent(t, (*range(3, 11), 12)) for t in (1, 2)])


if __name__ == "__main__":
    result = verify()
    REPORT.write_text(json.dumps(result, indent=2)+"\n")
    print(result["scalar"]["full"], len(result["separated"]), result["unequal_examples"],
          [row["fronts"] for row in result["consecutive"]])
