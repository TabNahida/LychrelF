"""Optimal binary parent multiplicities for two consecutive input widths.

Only the small-width audit enumerates integers. The 15-state recurrence
keeps a distribution of the two losses, including ties at the minimum.
"""
from __future__ import annotations

import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import binary_overlap, proof_replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT / "results/binary_peak.json"
LEAN = ROOT / "results/binary_peak_lean.json"
MODULES = (*binary_overlap.MODULES, "BinaryCapacity", "BinaryCost",
           "BinaryMass", "BinaryStrands", "BinaryPeak")
KEYS = ["BinaryPeak.combined", "BinaryPeak.oddSafe", "BinaryPeak.evenSafe",
        "BinaryPeak.attained", "BinaryPeak.optimal"]

STATES = tuple(product(range(-3, 2), range(-1, 2)))
ENTRY = (1, 0)   # after the unique leading pair q = r = 1


def transitions(w, z):
    for q, r in product(range(3), repeat=2):
        c, rem = divmod(q+z-r, 2)
        dest = (2*(q+w)-r, c)
        if not rem and dest in STATES:
            yield q, r, dest


EDGES = {v: tuple(transitions(*v)) for v in STATES}


def centers(p, w, z):
    """p remaining long positions, p-1 short. Return the two losses."""
    if p == 1:
        for m in (0, 1):
            if 2*m+w+z == 0:
                yield 0, 0
    else:
        for q, m in product(range(3), range(2)):
            if 3*q+2*w+z == 2*m:
                yield int(q != 1), 0


def frontier(p, steps):
    """Counts for three finite recurrences. None depends on actual digits.

    best minimizes total loss <= 8 and keeps every tie mode. low bounds
    short loss alone. thin tracks long loss and *free* short pairs.
    """
    check([t for t in EDGES[0, 0] if t[0] and t[1]] == [(1, 1, ENTRY)], "leading pair")
    best = {v: Counter(centers(p, *v)) for v in STATES}
    thin = best.copy()
    low = {v: 0 if best[v] else 3 for v in STATES}
    for h in range(steps):
        yield p+2*h+2, best, low, thin
        nxt, costs, rare = {}, {}, {}
        for v in STATES:
            counts, splits = Counter(), Counter()
            cost = 3
            for q, r, u in EDGES[v]:
                cost = min(cost, (r != 1)+low[u])
                for (l, t), n in best[u].items():
                    counts[l+(q != 1), t+(r != 1)] += n
                for (l, f), n in thin[u].items():
                    i = l+(q != 1)
                    if i <= p+2:
                        splits[i, min(p+2, f+(r == 1))] += n
            minimum = min([8, *map(sum, counts)])
            nxt[v] = Counter({k: n for k, n in counts.items() if sum(k) == minimum})
            costs[v], rare[v] = cost, splits
        best, low, thin = nxt, costs, rare


def peak_counts(d, best):
    return {(d//2-1-l, (d-1)//2-1-t): n for (l, t), n in best[ENTRY].items()}


def compare(rows, stop=18):
    """Ordinary integer addition, enumerating both domains independently."""
    prev = binary_overlap.images(2)
    for d in range(3, stop+1):
        now = binary_overlap.images(d)
        joint = Counter((len(now[y]), len(prev[y])) for y in now.keys() & prev.keys())
        best, low, thin = rows[d]
        m = max((a*b for a, b in joint), default=0)
        check({(1 << i, 1 << j): n for (i, j), n in peak_counts(d, best).items()} ==
              {k: n for k, n in joint.items() if k[0]*k[1] == m}, "tied optimal outputs")
        local = Counter()
        limit = 4-d%2
        cost = 3
        for (a, b), n in joint.items():
            i, j = a.bit_length()-1, b.bit_length()-1
            check((a, b) == (1 << i, 1 << j), "power of two")
            l = d//2-1-i
            if l <= limit:
                local[l, min(limit, j)] += n
            cost = min(cost, (d-1)//2-1-j)
        check(local == thin[ENTRY] and cost == low[ENTRY], "conditional frontier")
        prev = now


def classify():
    rows = {}
    for p in (1, 2):
        rows.update({d: (best, low, thin) for d, best, low, thin in frontier(p, 14)})
        start = 20+p
        # Entire vectors, including all unreachable/dead states.
        check(rows[start][0] == rows[start+2][0], "fixed optimal distribution")
        check(rows[14+5*p][1] == rows[16+5*p][1], "fixed short bound")
        values = [rows[start+2*i][2] for i in range(p+2)]
        coeff = (1, -2, 1) if p == 1 else (1, -3, 3, -1)
        for v, l, f in product(STATES, range(p+3), range(p+3)):
            check(sum(c*t[v][l, f] for c, t in zip(coeff, values)) == 0,
                  "vanishing vector difference")
    compare(rows)
    report = []
    for d in range(17, 29):
        best, low, thin = rows[d]
        k = (d-11)//2
        peaks = peak_counts(d, best)
        expected = {(k, k+1): 2 if d % 2 else 4}
        if d == 18:
            expected.update({(7, 0): 1, (6, 1): 1, (5, 2): 7, (4, 3): 3})
        check(peaks == expected, "optima by width")
        if d % 2 or d >= 22:
            check(low[ENTRY] == 3, "short count")
            top = {2: (1, 3)} if d % 2 else {
                1: (0, 1), 2: (1, 1), 3: (2, d-11), 4: (3, d-15)}
            for l, (f, n) in top.items():
                check(thin[ENTRY][l, f] == n, "conditional count")
            for l, f in thin[ENTRY]:
                check(l in top and f <= top[l][0] or d%2 and l == 3 and f <= 1,
                      "dominated pair")
        report.append(dict(width=d, optimal=[[a, b, n] for (a, b), n in sorted(peaks.items())]))
    return report


def target(k, e):
    check(k >= 3 and e in (0, 1), "parameters")
    if (k, e) == (3, 1):
        return "101010000110001001"
    return "10100"+"1"*(k+e)+"01"+"0"*k+"1001"


def sample(k, e):
    y = target(k, e)
    long = "10012"+"1"*(k-1)+"0"+"2"*e
    short = "1212"+"1"*k+"0"
    if (k, e) == (3, 1):
        profiles = (("100121120", ""), ("12121112", "0"))
    else:
        profiles = ((long, "1"*(1-e)), (short, "1"*e))
    for side, (q, m) in enumerate(profiles):
        check(q[0] == "1" and q[1:].count("1") == k+side, "multiplicity")
        for bit in (0, 1):
            # Two extreme choices for all free bits.
            high = "1"+"".join(str(bit if i == "1" else int(i)//2) for i in q[1:])
            low = "".join(str(int(s)-int(v)) for s, v in zip(q, high))
            x = high+m+low[::-1]
            check(len(x)+side == len(y) and binary_overlap.route(x, 1) == y, "profile")
    return y


def pad(word, w, high, copies):
    return (word[:w]+str(high)*copies+word[w:-w]+str(1-high)*copies+word[-w:])


def ring(e):
    entrance = 5+4*e
    phases = [target(4, e)]
    for _ in range(entrance+3):
        phases.append(binary_overlap.route(phases[-1], 1))

    def word(t, j, h):
        s = pad(phases[t], 8 if t < 9 else 9, 1-t%2, j)
        return pad(s, 2, t%2, h)

    for j in (0, 1, 2, 31):
        check(word(0, j, 0) == sample(4+j, e), "initial runs")
        for t in range(entrance+4):
            for h in ((0,) if t < entrance else (0, 1, 2, 37)):
                before = word(t, j, h)
                nxt = (entrance, h+1) if t == entrance+3 else (t+1, h)
                check(before[:2+(t < entrance)] != before[::-1][:2+(t < entrance)] and
                      binary_overlap.route(before, 1) == word(nxt[0], j, nxt[1]), "ring")
    return dict(entrance=entrance, phases=phases)


def verify():
    y = sample(3, 0)
    check(binary_overlap.route(y, 13) == "10"+"1"*10+"01"+"0"*11, "17 bits")
    z = sample(3, 1)
    root = binary_overlap.route(z, 4)
    check(binary_overlap.route(root, 4) == pad(root, 2, 0, 1), "18 bits")
    for e in (0, 1):
        for k in (5, 29, 494, 1024):
            sample(k, e)
    return dict(peaks=classify(), special=[y, z], rings=[ring(0), ring(1)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    store(REPORT, verify(), args.write)
    print("Checked optimal distributions, both frontiers and binary witnesses")
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN, proof_replay.verify(Path(tmp), MODULES, KEYS), args.write)
        print("Both kernels verified the sharp product and minimum bounds")


if __name__ == "__main__":
    main()
